# Tempered twisted induction from two comparison results

`TraceCriterion.inductionReduction` proves the implication
`TraceCriterion.InductionReduction`. Its hypotheses are the analytic
comparison for normalized exponents and the normalized trace formula for
the compact picture. The proof does not use the tempered trace criterion.

## Constructing the representation

`TemperedInduction.induced` works at any imaginary parameter $\nu$ where
the height twist of the inducing action is realized by a `TemperedOmega`
object $\sigma$ via a specified linear equivalence $j$. Its ordinary action
is `P.ρ ν`, and its twisting operator is `P.origin ν`, made into a linear
equivalence by `twistedInduction`. That theorem also gives the required
intertwining law. Admissibility is part of `P`.

The proof of `length_tempered` uses `TemperedInduction.embedding` from
`TemperedSectionEmbedding` to embed the ordinary action in normalized
induction of $\sigma$. By `leviInductionFiniteLength`, the latter has finite
group-algebra length, which passes to the embedded submodule. Apply the
analytic comparison to $\sigma$ in the direction from tempered constituents
to normalized exponents. Then `leviInductionNormalizedTempered` and
`IsNormalizedExponentTempered.of_injective_intertwining` transfer the
exponent condition to the section action. The reverse direction of the
analytic comparison gives tempered constituents there. Its unitarizability
hypothesis follows from `TemperedInduction.common_form`, which also gives
invariance under the twisting operator. The integral calculation appears in
`TemperedSectionIntegral` and `TemperedSectionForm`.

## Specialization to compact tests

`heightLatticeLaws` supplies a full lattice and height isomorphism for the
Levi. Choose the restriction equivalences and compact picture supplied by
`twistedInduction`. At zero the phase is one, so the original inducing object
and the identity equivalence realize the required twist. This gives one
ambient `TemperedOmega` before either test is chosen. For any test pair
related by the chart constant term, `CentreInduction.NormalizedTrace` at
zero computes its trace, and `TraceOrbitReduction.traceAt_zero` identifies
the resulting Levi distribution with the original trace.
