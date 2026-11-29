# Injectivity of leading cuspidal components

`Langlands.Global.leadingCuspidalInjectivity` proves
`Langlands.Global.LeadingCuspidalInjectivityStatement.{u}`. Let \(G\) be a
smooth connected reductive affine group of finite type over a number field
\(F\), with a closed matrix embedding and a supplied compatible family of
standard parabolics. Let \(K\) be a maximal compact subgroup of
\(G(\mathbb A_F)\) with Iwasawa coverage for the minimal standard parabolic.
The pullback of \(K\) to each standard Levi's adelic points must be maximal
compact there.

For these data, two automorphic functions on \(G(F)\backslash G(\mathbb A_F)\)
agree if the same supplied family of components satisfies
`IsGlobalLeadingCuspidalComponents` for both. Automorphy uses the given matrix
embedding and the pullback of \(K\) to the archimedean points.

`leadingCuspidalInjectivity` applies `leadingCuspidalInjectivityReduction` to
`parabolicCuspidalVanishing` and the exponent ascent obtained from
`cuspidalExponentAscent_of_boundedness`. The latter takes
`cuspidalExponentBoundedness`, `parabolicCuspidalVanishing`, and
`constantTermAutomorphy`. The boundedness proof uses a bound on fibres of the
parabolic height. The ascent proof uses that bound and the vanishing test for
bounded exponential polynomials on a line to obtain the nonexistence lemma of
§6.4. The reduction to that lemma then gives the ascent of Corollary 6.4.

The injectivity reduction subtracts the two families by linearity of the actual
constant terms and norm-one Levi cuspidal pairings. Every leading sum for the
difference is zero. Among its nonzero exponent components it chooses one of
minimal Levi semisimple rank with maximal real pairing against the cocharacter
defining the minimal parabolic. Directness of the unnormalized exponent
decomposition forces any such exponent outside the closed positive coroot
chamber. Ascent through a simple root with negative pairing would produce a
component of the same rank with strictly larger pairing against the cocharacter.
Thus all cuspidal projections of the difference vanish. The parabolic vanishing
criterion gives equality for positive matrix size, and the pairing with the
constant cusp form on the one-point group gives equality for matrix size zero.

The proof formalizes the injectivity assertion over number fields from
J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein
series*, J. Amer. Math. Soc. 37 (2024), 187–234. Theorem 6.3 and equation
(6.11a) are on p. 203, the nonexistence lemma and ascent corollary are in §6.4
(pp. 203–204), and the maximal-pairing argument is in §6.5 (pp. 204–205).
The vanishing criterion is (8.1) on p. 221. The registered journal PDF is
`bernstein-lapid-2024-meromorphic-continuation-eisenstein-published` with
SHA-256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
