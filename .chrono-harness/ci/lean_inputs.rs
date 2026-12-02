// Source binding for the registered Lake build and axiom audit.
// Lean checks the statements and proofs in the subsequent registered operation.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn check_inputs() -> (sources: [&'static str; 12])
    ensures sources@.len() == 12,
{
    [
        include_str!("../../.chrono-harness/ci/prepare-lean.sh"),
        include_str!("../../.chrono-harness/ci/test-build.py"),
        include_str!("../../DinovLean.lean"),
        include_str!("../../DinovLean/Angular4.lean"),
        include_str!("../../DinovLean/Axioms.lean"),
        include_str!("../../DinovLean/Covariance.lean"),
        include_str!("../../DinovLean/FourthHarmonic.lean"),
        include_str!("../../DinovLean/Gibbs.lean"),
        include_str!("../../DinovLean/ScalarInverse.lean"),
        include_str!("../../DinovLean/WitnessProperties.lean"),
        include_str!("../../build.sh"),
        include_str!("../../lakefile.toml"),
    ]
}
}
