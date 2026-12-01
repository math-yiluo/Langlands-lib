# Relative truncation on a standard Levi

`StandardParabolicFamily.relativeTruncation_eq_truncation_leviSlice` compares
relative truncation for a standard parabolic \(R\) with ordinary truncation on
its Levi \(M_R\). For a continuous function \(\phi\) invariant on the left
under \(U_R(\mathbb A)M_R(F)\), the comparison at \(j(m)k\) uses the slice
\(v\mapsto\phi(j(v)k)\), where \(j\) is the Levi inclusion and \(k\in K\).
The compact for ordinary truncation is the Levi projection of
\(R(\mathbb A)\cap K\). Both cutoff parameters are in the real cocharacter
space of the common maximal split torus.

The simple roots of \(M_R\) are the roots indexing \(R\), so the two signed
finite sums have the same indices and signs. The nested parabolic presentation
identifies each rational coset space \(Q(F)\backslash R(F)\) with
\((Q\cap M_R)(F)\backslash M_R(F)\). A representative carried across this
equivalence can differ by an element of \(Q(F)\). The ambient constant term
and cutoff are invariant under this change. The constant-term comparison
uses `intrinsicRadicalConstantTerm` to integrate along the inner radical in
the Levi. Left invariance of \(\phi\) under \(U_R(\mathbb A)\) and the
probability normalization account for the outer radical factor.

The projected Iwasawa compact computes the same height on the Levi point as
the ambient height at \(j(m)k\). The two cutoff weights agree on the span of
the coroots of \(M_R\), where they have the same defining values. They also
both vanish on the root annihilator. The level projection decomposes the
argument into these two subspaces and gives equality of the cutoff functions.

`StandardParabolicFamily.relativeTruncation_outerRadical_mul` proves
invariance under left multiplication by \(U_R(\mathbb A)\). Each
representative in \(R(F)\) conjugates the multiplying element back into
\(U_R(\mathbb A)\subseteq U_Q(\mathbb A)\). This conjugate preserves the
inner constant term and the ambient minimal Iwasawa height in that summand.

## Sources

J. Arthur, *An introduction to the trace formula* (2005), printed p. 73
(volume PDF p. 85), defines relative truncation with the sign, rational cosets
and radical average used here. The height comparison uses the Iwasawa height
on printed pp. 23–24 (PDF pp. 35–36). The registered volume is
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.

E. Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series* (2011), printed pp. 312 and 318 (volume PDF pp. 321 and
327), gives the relative sum and uses the Levi truncation in its integral
over the norm-one Levi. The pointwise identities here are derived from the
relative sum using the actual groups, cosets and measures described above.
The registered volume is `lapid-2011-asymptotic-inner-product-truncated-eisenstein`,
SHA-256 `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
