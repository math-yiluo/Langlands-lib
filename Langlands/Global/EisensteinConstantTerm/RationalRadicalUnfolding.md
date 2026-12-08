# Unfolding under rational invariance of the inner radical

`geometricLemmaUnfolding_of_structure_of_rational_radical_invariant` uses left
invariance under the rational points of the inner radical \(U'\) in addition
to the adelic \(U\)-invariance. For a point of the left rational stabilizer,
the subgroup datum puts its conjugate in \(U'(F)\), which gives the required
invariance of the left integrand. The right integral averages over the rational
quotient of \(U'\) and uses the same hypothesis. The formulation with
rational \(P(F)\)-invariance follows from the inclusion \(U'(F)\subseteq P(F)\).

The ambient group is `G(𝔸)` with the discrete subgroup `G(F)`. The rational lattices of the
adelic radicals are their intersections with `G(F)` (`rationalSubgroup_range_eq_latticeOf`), and
the Library's normalized measures are the normalized Haar measures `normalizedHaar` of these
lattices (`normalizedHaarMeasure_eq_normalizedHaar`). Compact covers come from the compactness
of the rational quotients of smooth connected unipotent groups and of the stabilizers.

The two discrete groups of the statement are identified with the abstract ones:
`stabilizerRationalSubgroup = V ∩ G(F) ∩ w U'(𝔸) w⁻¹` by item 1 of the structure and the
inclusion `U'(F) ⊆ P(F)`, and `intertwiningRationalSubgroup = V' ∩ G(F) ∩ w U'(𝔸) w⁻¹` by
definition. The quotient integrals with chosen representatives become fundamental-domain
integrals (`integral_discreteQuotientMeasure_out` and its companions), the constant term becomes
a fundamental-domain average (`subgroupConstantTerm_eq_setIntegral`), and
`integral_unfolding_eq` applies.
