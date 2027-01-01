# Compact generation and split scalars for unitary groups

Let $E/F$ be a quadratic extension of p-adic fields, with conjugation $σ$.
`compactSpan.unitary` proves that compact subgroups generate the quasi-split
unitary group in either parity. `TorusGeneration.unitary` gives the corresponding
generation criterion on every standard Levi at the image of any element of
$F^\times$ of positive valuation. In particular, `unitary_uniformizer` uses
the image of a uniformizer of $F$. Its order in $E$ need only be positive.

These assertions are derived inputs to the unramified comparisons in AGIKMS,
§1.7 and the reduction of Theorem 1.8.1 in §§2.1–2.3, using the signed form
of Appendix A.3 and Arthur's normalization in *The Endoscopic Classification
of Representations*, §2.3.

For the complete flag, the Levi is diagonal by `diagonal_allCuts`. The signed
antidiagonal equation for such a matrix $t$ gives
$t_i σ(t_{i^*})=1$ for opposite indices. Thus $x=t_i t_{i^*}$ has norm one.
If $x$ were nonintegral, its inverse would be integral and conjugating that
inverse would make $x$ integral. By `pairedDiagonal_mul`, the entries of
$twt$ for the long representative $w$ are those of $w$ multiplied by these
integral products. Applying the same argument to the inverse matrices gives
$twt$ in the integral model. The compact subgroup criterion of
`ClassicalReversal` applies to this model. The Iwasawa compact used for the
cover may be chosen independently. For the radical, restrict the general
linear compact containment theorem to the closed unitary group.

For an arbitrary flag, `unitaryAxis` chooses the central cocharacter at the
first slot of a GL block. `read_unitary` evaluates it on a base-field unit
and reads the components by the inverse Levi equivalence. The block entries
are given by `UnitaryCentralScalarProof`'s exponent calculation, with the
chosen left block receiving the scalar and the smaller unitary group the
identity. `ord_algebraMap_eq_mul` and `ord_algebraMap_pos` give the required
positive order over $E$. The result follows by `TorusGeneration.residual`.
