# Components represented by the compact part of the initial Cartan

Let \(F\) be a relative coroot family for \(S\) and let \(P\) have split
part contained in that of \(S\). Write \(M\) for the zero Levi of \(P\)
and \(D\) for the zero Levi of \(S\). The homomorphism
`nestedZeroGroupInclusion` from the norm-one group of \(D\) to \(M\) uses
the identification of \(D\) with the zero Levi of the inner parabolic in
\(M\). On ambient group elements it is the inclusion.

Let \(B\) be the Cartan subgroup for the compact Cartan of \(D\) cut out by
the Cartan of \(F\). Define `F.cartanComponents P hle` to be
\[
U=M^\circ Z(M)B
\]
inside \(M\), using that inclusion. The equivalence
`exists_zeroLeviCartanGroup_equiv` identifies \(B\) with the compact part
of the original Cartan and preserves the underlying elements.

## Normality

For an ambient group of inner type, the inner pair in \(M\) satisfies
`exists_compactLevi_mul_component` from `ParabolicCosetResolution`. Thus every
component of \(M\) meets \(D\). This zero Levi equals its own norm-one group.
Its compact Cartan is elliptic, so `surjective_cartanNormalizerComponentMap`
provides a representative normalizing \(B\) in each component of \(D\).
Continuity of the inclusion sends the identity component into \(M^\circ\).
Consequently each element of \(M\) is a product of an element normalizing
\(B\) and an element of \(M^\circ\). The first normalizes both factors of
\(U=(M^\circ Z(M))B\), and the second belongs to \(U\). Thus \(U\) is normal.

## Relative decomposition criterion

Suppose \(F\) has length \(n+1\), \(P\) is its coroot coarsening and the
ambient group realizes full real points. Take irreducible discrete series
\(\rho\) of \(D\) satisfying the relative parity test and having the
specified series vector at \(F.X\). Take an imaginary exponent \(\nu\)
vanishing on the selected coroots. Exclude each single flip by any ambient
group element. Let \(d\) be the complex finrank of the commutant of the
original normalized induction. Assume the Levi of \(P\) is the whole group or
\[
(d-1)[U:M^\circ Z(M)]<2^{n+1},
\]
with natural subtraction. Then `S.HasCayleyDecomposition ρ ν` holds.

As in `CayleyStabilizerCount`, choose a chamber with the coarsening element
in its closure. The relative family gives a generating family in the inner
pair and the inner parameter is zero. Its induction has a fine sum of some
length \(m\). The inclusion of the compact Cartan part gives the Cartan
bound for \(U\) by `hasComponentCartanBound_zeroLeviParabolic_iff` in that
chamber. Cuspidality passes to the inner pair. Hence `CayleyCentralIndex`
gives \(2^{n+1}\le m[U:M^\circ Z(M)]\), forcing \(d\le m\) in the numerical
branch. Chamber equivalence preserves the commutant finrank. The whole-Levi
branch needs no such estimate. Lift the fine sum by `CayleyRefinement`,
transport it back and use its equivalence with the per-datum conclusion.
