# Refinement in stages at zero outer parameters

At zero outer parameters the fine exponents are the real inner exponents viewed
in \(\mathbb C\). The chosen identifications with the inner induced models factor
through `yEquiv` to supply the refinement isomorphisms. On pure tensors,
`yEquiv_eval` identifies the two evaluations of the inner sections at the
identity. The resulting equality of the coefficient maps identifies
`refinementSourceEquiv` with `coarseStagesEquiv` after applying the inner
identifications to the outer section. The exponent cast preserves the section.

The target comparison uses `refinementTargetEquiv_eq_inducedCast` to apply
the source comparison to the permuted coarse data. The cast preserves the flat
section. Independently of the parameters, conjugation by the source and target
equivalences yields the pointwise relation required by
`isIntertwiningIntegral_of_refinement`. This gives the coarse integral whenever
the fine integral exists and the coarse blocks are admissible.
