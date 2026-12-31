# Lower bound for the index under translation by a cocharacter

`Iwahori.cocharacterIndexBound` proves `CocharacterIndexBoundStatement`
in one chart. For an integral invariant form giving \(q-p\) on the roots,
descend its negative to a rational cocharacter \(\nu\) by
`Chart.Realizes.exists_inApartment`. Its value \(g\) on the uniformizer
conjugates the full fixers as required by `FacetCocharacterStep`.

Take \(Q\) to be the rational points of the dynamic parabolic of \(\nu\)
and \(V\) the sum of the nonnegative weight spaces in the rational Lie
algebra. Write \(L_p,L_q\) for the two depth-zero Lie lattices. On \(V\)
the second lattice is contained in the first. Indeed the shift in the
root bound is the cocharacter weight, and the negative-weight coordinates
vanish on \(V\). Conversely, any vector of \(L_p\) is a sum of an element of
\(L_p\cap V\) and one of \(L_q\). Use `exists_radical_projection` to split
off the strictly positive root coordinates. The positive part belongs to
the Lie radical, which is in \(V\) by `LeviKillingPairing.range_unipotentHom`.
The remaining coordinates meet the bounds at \(q\). Taking sums with
\(L_q\) and using the relative index of a pullback shows that restricting
to \(V\) preserves the index.

The dynamic parabolic is smooth and closed. Use the lemmas
`range_targetMapLinear_parabolicHom` and
`exists_linearEquiv_modularCharacter` in `RaoParabolicProof` to obtain the
automorphism \(T\) of \(V\) induced by \(g^{-1}\), with
\(\Delta_Q(g)^{-1}=|\det T|\). These lemmas apply in either field
characteristic. Transport of the geometric bounds implies
\(T^{-1}(L_p\cap V)=L_q\cap V\). Thus `Iwahori.relIndex_eq_det` identifies
the lattice index with the inverse modulus. The group inequality
`Iwahori.inv_modulus_le_relIndex` bounds it by the required index at any
compact open subgroup of the ambient group.
