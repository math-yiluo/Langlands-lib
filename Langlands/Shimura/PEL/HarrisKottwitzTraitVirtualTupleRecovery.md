# Recovering geometric correspondence fixed points from translated tuples

`IntegralRepresentation.TraitVirtualTupleRecoveryStatement` gives the
converse to `traitVirtualTuple` and a criterion for equality of geometric
fixed points. Fix the prime-local Harris data, integral representations
`RW` and `RU` at tame levels \(W\) and \(U\), and two arrows
\(a,b : W \to U\). Assume \(U\) is sufficiently small. For a place \(v\)
over \(p\) and \(m \in \mathbb N\), put \(S =\) `traitGeometricBase v` and
\(\varphi =\) `traitGeometricFrobenius v m`.

Write \(Y_f\) for the translate of a leveled tuple \(Y\) by \(f\). For each
geometric fixed point \(z\) of the trait correspondence with these two legs
and the indicated Frobenius power, write \(T_z\) for the representative of
`traitVirtualTuple v RW RU a b m hU z` and \(u_z\) for its `virtualIso`.
The statement has two parts.

1. Given any tuple \(Y\) at level \(W\) over \(S\) and any leveled isomorphism
   \(e : \varphi^*Y_b \to Y_a\), there exist a fixed point \(z\) and a
   leveled isomorphism \(i : T_z \to Y\) at \(W\) satisfying
   \[
   i_a \circ u_z = e \circ \varphi^*(i_b).
   \]
   This is equality of the two isomorphisms at level \(U\).
2. Any leveled isomorphism \(T_z \to T_{z'}\) at \(W\) implies \(z=z'\).
   It requires no compatibility with the virtual isomorphisms. In particular,
   two comparisons with the same \(Y\) give the same point by composition
   with the inverse of the second comparison.

These are consequences of the componentwise interpretation of the
representing isomorphism in `FixedTuple.represents`. The criterion
`levelMap_eq_precomp_iff_existsUnique_iso` relates the translated
isomorphism on the sole component of \(S\) to the equation used by
`traitFixedPointHomEquiv`. The smallness argument for the displayed
square takes place entirely at \(U\), by `WithAwayLevel.Iso.eq_of_small`.
The assertion imposes no separate smallness hypothesis on \(W\) and
allows \(m=0\).
