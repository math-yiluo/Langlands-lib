# Rational descent of positions in a geometric subsystem

`facetPositionDescent` proves `FacetPositionDescentStatement` by applying
`facetPositionDescentReduction` to `facetSubgroupCarry` and
`facetTameRepresentative`.

Under the hypotheses of the statement, `facetSubgroupCarry` gives a rational
subgroup element \(m\) and a point \(w\) in the coordinates of the changed
chart. For \(n' = i(m)n\), the relation `C.CarriesTo g v w n'` gives both the
transport of all Lie bounds and the character displacements.

The reduction shows that the values of \(w\) on the roots in \(R\) and on
the restrictions of rational characters have denominators prime to the
residue characteristic. For a root, its value is the depth of the changed
root vector. Transport by the inverse of \(n'\) computes that depth in the
original chart on a vector fixed by the subgroup fixing the tame field.
For a character, the displacement combines a valuation in the tame field
with an integral height of \(n'\).

`facetTameRepresentative` now gives a tame point with the same values on
both sets. Equality on roots preserves every Lie bound, and equality on
restricted characters preserves the displacements. Thus the same \(m\)
works for this point. Since \(n'\) is rational, its adjoint action commutes
with Galois, so the transported bounds inherit Galois stability from those
at \(v\). Realization of the changed transport converts stability into the
position condition. Together with tameness and the unchanged denominator
condition on the depth, this gives admissibility.
