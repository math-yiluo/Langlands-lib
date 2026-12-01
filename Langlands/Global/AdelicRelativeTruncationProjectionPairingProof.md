# Proof that the relative truncation is a projection on the Levi quotient

`Langlands.Global.relativeTruncationProjectionPairing` proves
`Langlands.Global.RelativeTruncationProjectionPairingStatement`. Let \(Q\) be a standard parabolic
with Levi \(M=M_Q\) and inclusion \(j:M\to G\), and let \(\phi,\psi\in\mathcal A_Q\) and
\(g\in G(\mathbb A)\). For \(T\) sufficiently regular, the pairings over
\(M(F)\backslash M(\mathbb A)^1\) of \(m\mapsto\Lambda^{T,Q}\phi(j(m)g)\) with
\(\Lambda^{T,Q}\psi(j(m)g)\) and with \(\psi(j(m)g)\) converge absolutely and agree.

The proof restricts \(\Lambda^{T,Q}\) to Levi slices, where it becomes Arthur's truncation on
\(M\). The identity then follows from the norm-one projection pairing
`ArthurTruncation.exists_truncation_projectionPairing` on \(M\).

## One standard Levi

`StandardParabolicFamily.exists_relativeTruncation_projectionPairing` proves the identity for a
fixed standard index \(J\) of a standard parabolic family, with the canonical quotient Haar
measure `normOneRationalQuotientHaarMeasure F M`. The hypotheses are a maximal compact \(K\)
that is Iwasawa for the minimal parabolic, and a finset \(S_R\) with underlying set \(J\).

*Data on the Levi.* The Levi \(M\) carries the common maximal split torus and generic
cocharacter (`intrinsicStandardRootData`). It also carries reflection data from
`relativeRootReflectionExistence` and the bijectivity of character restriction from
`bijective_restrictToTorus_minimal`. The projected compact \(\pi(P(\mathbb A)\cap K)\) is
Iwasawa for the minimal parabolic of \(M\) (`projectedLevi_isIwasawaCompact`). The matrix
embedding restricted along \(j\) stays closed. The threshold \(c\) is the threshold of the
norm-one projection pairing on \(M\) for these data. A simple root of \(M\) is a simple root
of \(G\) in \(J\), so \(\alpha(T)>c\) for all simple roots of \(G\) gives the same for \(M\).

*Decomposition of \(g\).* The Iwasawa decomposition for the parabolic of \(J\) comes from its
radical-Levi coordinates (`ParabolicIwasawaMeasure.coordinates`). It writes
\(g=n\,j(m_0)\,k\) with \(n\in U_J(\mathbb A)\), \(m_0\in M(\mathbb A)\) and \(k\in K\). A split
component \(A_M\) of \(M\) (`splitComponentStatement`) factors through the maximal split torus
centrally. `positivePointMap_mul_normOneFactor` writes \(m_0=z\,n_1\), where \(z\) is the image
of a positive point of \(A_M\) and \(n_1\in M(\mathbb A)^1\). The point \(z\) is central in
\(M(\mathbb A)\).

*The slice identity.* For \(v\in M(\mathbb A)\), conjugation by \(j(v)\) preserves
\(U_J(\mathbb A)\). Then \(j(v)\,g=n'\,j(v\,n_1\,z)\,k\) with \(n'\in U_J(\mathbb A)\). By
`relativeTruncation_outerRadical_mul` and `relativeTruncation_eq_truncation_leviSlice`,
\(\Lambda^{T,Q}\phi(j(v)g)\) equals the truncation on \(M\), for the projected compact, of
\(w\mapsto\phi(j(w)k)\) at \(v\,n_1\,z\). `truncation_rightTranslate_splitCentral` moves the
central factor into the function. The result is the truncation of
\(w\mapsto\phi(j(w z)k)\) at \(v\,n_1\). Left invariance under \(U_J(\mathbb A)\) gives
\(\psi(j(v)g)=\psi(j(v n_1 z)k)\) in the same way.

*Automorphy of the slices.* Conjugation by the central point \(j(z)\) preserves
\(U_J(\mathbb A)M(F)\). So the left translate \(y\mapsto\theta(j(z)y)\) of an automorphic form
\(\theta\) on \(U_J(\mathbb A)M(F)\backslash G(\mathbb A)\) is again one.
`exists_leviCompact_isAutomorphicOn_normalizedLeviValue` makes its normalized Levi slices
\(m\mapsto\delta_P(m)^{-1/2}\theta(j(z)j(m)k)\) automorphic forms on \(M\). On
\(M(\mathbb A)^1\) the modulus factor is one, so these slices agree there with
\(w\mapsto\theta(j(wz)k)\). For \(\phi\), `rationalAutomorphicRealization` writes the slice as the
evaluation of a smooth rational function. That function has uniform moderate growth
(`adelicAutomorphicUniformGrowth`) when the matrix size is positive. For \(\psi\), the slice is
continuous, left \(M(F)\)-invariant and of moderate growth.

*Pairing on \(M\).* Truncation at a norm-one point only depends on the values of the function on
\(M(\mathbb A)^1\) (`truncation_congr_on_normOne`). Hence both integrands of the statement, at the
representative \(q\) of a quotient point, are the integrands of the norm-one pairing on \(M\) at
\(q\,n_1\). Truncations of left \(M(F)\)-invariant functions are left \(M(F)\)-invariant
(`ArthurTruncation.Idempotence.truncation_rational_mul`). Right translation by \(n_1\) preserves
the quotient Haar measure (`measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure`).
Together these move integrability and integrals from \(q\,n_1\) back to \(q\). The norm-one
pairing on \(M\) then gives both integrability statements and the equality.

## The statement

`relativeTruncationProjectionPairing` takes for \(c_0\) the maximum of the thresholds of the
previous theorem over all subsets \(S_Q\) of the simple roots. Each such \(S_Q\) is the underlying
set of its standard index `finsetIndex`. The statement allows an arbitrary Haar measure
\(\mu_M\) on \(M(\mathbb A)^1\). By uniqueness of Haar measure it equals
`haarScalarFactor` \(\mu_M\) times the fixed Haar measure, and the quotient measure scales by the
same factor. Integrability and the equality of integrals are preserved by this scaling.

The proof uses the maximal compactness of \(K\) and its Iwasawa property for the minimal parabolic.
It does not use the two further hypotheses of the statement on \(K\).

## Supporting modules

* `Langlands.Global.ArthurNormOneTruncationProjectionPairing`: the norm-one projection pairing.
* `Langlands.Global.ArthurNormOneTruncationSummand`, `Langlands.Global.ArthurNormOneParabolicPairing`,
  `Langlands.Global.AdelicNormOneRadicalAverage` and `Langlands.Global.ArthurTruncationCutoffMajorant`:
  the unfolding of one proper term of the truncation on the norm-one quotient.
* `Langlands.Global.AdelicProjectedLeviIwasawaHeight` and
  `Langlands.Global.AdelicRelativeTruncationLeviSlice`: the projected compact and the comparison
  of relative truncation with truncation on the Levi.

## Sources

J. Arthur, *An introduction to the trace formula* (2005), Proposition 13.1 and the remark after
its proof, pp. 68–69 (volume PDF pp. 80–81), and the relative truncation on p. 73 (PDF p. 85).
The registered volume is `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.

J. Arthur, *A trace formula for reductive groups II*, Compositio Math. 40 (1980), Lemma 1.3 and
the remark after its proof, pp. 91–92 (PDF pp. 6–7), registered as
`arthur-1980-trace-formula-reductive-groups-II`, SHA-256
`12f250ae40730909b8cc1e9c0d679840fd0e57676f2772800f8688c125b6440f`.

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series* (2011).
On p. 318 (PDF p. 327) Lapid writes integrals of relatively truncated forms as integrals over
the Levi quotient. In §5.2, p. 320 (PDF p. 329), he uses this identity integrated over
\(P\backslash G(\mathbb A)^1\) against \(\tau_P(H_P(g)-T)\). The proof of Lemma 5 on p. 321
(PDF p. 330) invokes "the fact that \(\Lambda^T\) is a projection". The registered volume is
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, SHA-256
`760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.

*The sign of the relative truncation.* The reduction to the Levi uses the relative truncation
with Arthur's sign. The summand indexed by a standard parabolic \(R\subseteq Q\) carries
\((-1)^{\dim\mathfrak a_R^Q}\) (Arthur 2005, p. 73, PDF p. 85). For \(R=Q\) this sign is \(+1\),
and \(\Lambda^{T,Q}\) restricts on each slice to Arthur's truncation for \(M\). Lapid (2011,
p. 312, PDF p. 321) prints the sign \((-1)^{\dim\mathfrak a_R^G}\). It differs from Arthur's by
the constant factor \((-1)^{\dim\mathfrak a_Q^G}\). That factor multiplies the product
\(\Lambda^{T,Q}\phi\,\overline{\psi}\) with one relative truncation. It cancels in the product
\(\Lambda^{T,Q}\phi\,\overline{\Lambda^{T,Q}\psi}\) with two. So the identity proved here, and
the identity displayed on Lapid's p. 320, hold for Arthur's sign. With Lapid's printed sign they
hold up to the factor \((-1)^{\dim\mathfrak a_Q^G}\).

The Lean proof carries out the reduction pointwise along the slices \(m\mapsto j(m)g\). It
separates the central split component of the Levi part of \(g\) from its norm-one part. This
separation is derived from the decompositions described above.
