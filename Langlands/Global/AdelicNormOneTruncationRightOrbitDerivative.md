# Right-orbit derivatives of a norm-one single-truncation pairing

The module `Langlands.Global.AdelicNormOneTruncationRightOrbitDerivative` (namespace
`Langlands.Global.ArthurTruncation`) has the setting of
`Langlands.Global.AdelicNormOneTruncationPairingDerivative`: a connected reductive group
\(G\) over a number field \(F\), smooth of relative dimension \(d\), with the commutator calculus
hypothesis `AdelicDifferentialCommutator`, a maximal split torus with generic cocharacter
\(\nu\), relative root reflection data, a compact subgroup \(K\) in Iwasawa position for the
minimal parabolic, the bijectivity hypothesis on characters used to define Arthur's
truncation \(\Lambda^{T}\), a closed matrix representation \(\rho\) of positive size, and a
norm-one Lie atlas of dimension \(e\). Functions are elements of
`FinitePlotSmoothRationalFunctions` (smooth functions on \(G(\mathbb A)\), left invariant
under \(G(F)\)), on which the complexified enveloping algebra of \(G(F_\infty)\) acts by
right differentiation (`adelicEnvelopingAction`) and \(G(F_\infty)\) acts by right
translation \(R(k)\). `HasAdelicUniformPolynomialGrowth` says that there is one natural
exponent \(p\) such that for every enveloping element \(a\), \(|(af)(x)|\) is bounded by a
constant times the \(p\)-th power of the height of \(x\).

## Statement

`exists_hasDerivAt_normOneSingleTruncationPairing_rightOrbit`. There is a constant \(c\)
with the following property. For every real tangent vector \(X\) at the identity of
\(G(F_\infty)\) there is a curve \(t \mapsto k_t\) in \(G(F_\infty)\) with \(k_0 = 1\) such that,
for every truncation parameter \(T\) with \(\langle\alpha, T\rangle > c\) for all simple roots
\(\alpha\) and all \(f, g\) of uniform polynomial growth, with \(a = X\) as an element of the
enveloping algebra (`adelicDirectionalWordEnveloping [X]`):

- the kernels \(\Lambda^{T}f\,\bar g\), \(\Lambda^{T}(af)\,\bar g\) and \(\Lambda^{T}f\,\overline{ag}\)
  (`normOneSingleTruncationKernel`) are integrable on \(G(F)\backslash G(\mathbb A)^1\);
- the function
  \(t \mapsto \int_{G(F)\backslash G(\mathbb A)^1} \Lambda^{T}(R(k_t)f)\,\overline{R(k_t)g}\)
  has derivative
  \(\int \Lambda^{T}(af)\,\bar g + \int \Lambda^{T}f\,\overline{ag}\) at \(t = 0\).

The curve depends only on \(X\), not on \(T\), \(f\) or \(g\).

## Proof

The constant \(c\) is the constant of `exists_hasDerivAt_normOneSingleTruncationPairing`,
which is applied to the families \(f_t = R(k_t)f\), \(df_t = R(k_t)(af)\),
\(g_t = R(k_t)g\), \(dg_t = R(k_t)(ag)\) on a ball \(B(0,\varepsilon)\). The curve and
\(\varepsilon\) come from `exists_groupDirectionalCurve`: \(k_t\) is continuous on the closed
ball and \(\frac{d}{dt} u(y k_t) = (Xu)(y k_t)\) for every smooth \(u\) on \(G(F_\infty)\). Applied
to the archimedean slices of \(f\) and \(g\), this gives the pointwise derivatives, since
\(X\) acts on \(f\) as the directional derivative of its slices
(`evaluate_adelicDirectionalWordEnveloping`, `adelicDirectionalValue_pair`).

The other hypotheses are checked as follows.

- Continuity and left \(G(F)\)-invariance hold for every element of the function space
  (`evaluate_rational_mul`); joint continuity of \((t,x) \mapsto R(k_t)(af)(x)\) holds on the
  closed ball because the curve is continuous there.
- The function \(f\) has a compact open finite level \(L\) (`finiteSmooth_hasFiniteLevel`),
  which \(af\) keeps (`finitePlotSmoothEnvelopingAction_preserves_level`) and which archimedean
  right translations keep, because they commute with finite ones (`factors_commute`). Hence the
  restrictions of \(R(k_t)f\) and \(R(k_t)(af)\) to \(G(\mathbb A)^1\) are smooth of level \(L\)
  (`isNormOneCr_evaluate_of_level`).
- Every norm-one differential operator of a restriction is, in absolute value, an ambient
  enveloping derivative (`exists_normOneDifferential_eq_envelopingRestriction`). The
  translates \(R(k)f\), \(k\) in the compact image \(C\) of the closed ball, have enveloping
  derivatives bounded uniformly in \(k \in C\) by the \(p\)-th power of the height: this is
  `exists_uniformGrowth_plotSmoothRightTranslation` of
  `Langlands.Global.AdelicCompactRightTranslateGrowth`, applied to the slices of \(f\), with the
  height compared to the source norm (`adelicHeight_eq_scalar_mul_sourceNorm`). The same
  holds for \(af\), whose enveloping derivatives are those of \(f\) by the products \(ba\).
- For \(g\) with exponent \(n\), the same compact bound with \(b = 1\) gives
  \(|R(k_t)g(x)| \leq C\lVert x\rVert^{n}\), which is raised to exponent \(n+1 \geq 1\) using the
  positive lower bound of the source norm (`exists_pos_le_adelicSourceNorm`); similarly for
  \(ag\).

At \(t = 0\), \(k_0 = 1\) and the translates are \(f\), \(af\), \(g\), \(ag\), which gives the
stated integrability and derivative.

## Provenance

The derivative of the truncated pairing along a right orbit is an internal step toward the
adjointness of the centre of the Levi enveloping algebra for Lapid's regularized integral.
It plays the role, for the archimedean differential, of the right-equivariance argument of
[M. Zydor, *Periods of automorphic forms over reductive subgroups*, arXiv:1903.01697v2,
Theorem 4.1(4), p. 33](https://arxiv.org/pdf/1903.01697v2#page=33), where the truncated period
of a right translate is compared with the original one.
