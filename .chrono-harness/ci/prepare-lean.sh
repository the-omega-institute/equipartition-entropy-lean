#!/bin/sh
set -eu

# Use the Lean pin consumed by the documented local Lake build.
pin=$(cat lean-toolchain)
case "$pin" in
    leanprover/lean4:v*) version=${pin#leanprover/lean4:v} ;;
    *) printf "Unsupported Lean pin: %s\n" "$pin" >&2; exit 1 ;;
esac
# The workflow-pinned mise does not register the lean shorthand.
tool="github:leanprover/lean4@$version"
mise install "$tool"
mise exec "$tool" -- lake exe cache get \
    Mathlib.Analysis.Calculus.Deriv.MeanValue \
    Mathlib.Analysis.Real.Pi.Bounds \
    Mathlib.Analysis.SpecialFunctions.Gamma.Basic \
    Mathlib.Analysis.SpecialFunctions.ImproperIntegrals \
    Mathlib.Analysis.SpecialFunctions.Integrals.Basic \
    Mathlib.Analysis.SpecialFunctions.Sqrt \
    Mathlib.InformationTheory.KullbackLeibler.KLFun \
    Mathlib.LinearAlgebra.Matrix.PosDef \
    Mathlib.MeasureTheory.Integral.Prod \
    Mathlib.Probability.Moments.Covariance \
    Mathlib.Tactic \
    Mathlib.Topology.Order.IntermediateValue
tool_dir=$(mise where "$tool")
printf "%s/bin\n" "$tool_dir" >> "${GITHUB_PATH:?}"
