# Differentiation of a single-truncation pairing on the norm-one quotient

The module `Langlands.Global.AdelicNormOneTruncationPairingDerivative` (namespace
`Langlands.Global.ArthurTruncation`) works over a number field \(F\) with a connected
reductive group \(G\) over \(F\), smooth of relative dimension \(d\), a maximal split torus
\(T \to G\), a generic cocharacter \(\nu\) fixing the minimal parabolic \(P_0\), relative root
reflection data, a compact subgroup \(K\) of \(G(\mathbb A)\) in Iwasawa position for \(P_0\),
the bijectivity hypothesis on the restriction of characters to \(T\) used to define the
truncation, a matrix representation \(\rho\) of \(G\) of positive size, closed as a subgroup,
whose height \(\lVert x\rVert\) (`adelicSourceNorm`) measures growth, and an embedded Lie atlas
of dimension \(e\) of the archimedean norm-one subgroup. \(\Lambda^{T}\) is Arthur's truncation
operator with parameter \(T \in \mathfrak a_0\) (`truncation`), \(\Gamma = G(F)\), and \(\mu\) is the
Haar measure on the norm-one quotient \(Q = G(F)\backslash G(\mathbb A)^1\)
(`normOneRationalQuotientHaarMeasure`).

## Definition

`normOneSingleTruncationKernel T φ ψ` is the function
\(q \mapsto \Lambda^{T}\varphi(x_q)\,\overline{\psi(x_q)}\) on \(Q\), where \(x_q\) is the chosen
representative of \(q\) in \(G(\mathbb A)^1\).

## Statement

`exists_hasDerivAt_normOneSingleTruncationPairing`. There is a constant \(c\) such that the
following holds for every \(T\) with \(\langle\alpha, T\rangle > c\) for all simple roots
\(\alpha\). Let \(L\) be a compact open subgroup of \(G(\mathbb A_f)\), \(p \in \mathbb R\),
\(n \geq 1\), and let \(f, df, g, dg : \mathbb R \to (G(\mathbb A) \to \mathbb C)\) be families
on the ball \(S = B(t_0, r)\), \(r > 0\), such that:

- for \(t \in S\), \(f_t\), \(g_t\), \(dg_t\) are continuous, and \((t,x) \mapsto df_t(x)\) is
  continuous on \(\bar B(t_0,r) \times G(\mathbb A)\);
- for \(t \in S\), \(f_t\), \(df_t\), \(g_t\), \(dg_t\) are left \(G(F)\)-invariant;
- for \(t \in S\), the restrictions of \(f_t\) and \(df_t\) to \(G(\mathbb A)^1\) are smooth of
  level \(L\) in the norm-one atlas (`IsNormOneCr`);
- for every norm-one differential operator \(X\) (`NormOneDifferentialWord`) there is
  \(B \geq 0\) with \(|Xf_t(x)| \leq B\lVert x\rVert^p\) and \(|X df_t(x)| \leq B\lVert x\rVert^p\)
  for \(t \in S\) and \(x \in G(\mathbb A)^1\);
- there is \(C \geq 0\) with \(|g_t(x)| \leq C\lVert x\rVert^n\) and \(|dg_t(x)| \leq C\lVert x\rVert^n\)
  for \(t \in S\) and \(x \in G(\mathbb A)^1\);
- for \(t \in S\) and every \(x\), \(s \mapsto f_s(x)\) has derivative \(df_t(x)\) at \(t\), and
  \(s \mapsto g_s(x)\) has derivative \(dg_t(x)\) at \(t\).

Then the kernels \(\Lambda^{T}f_{t_0}\,\overline{g_{t_0}}\),
\(\Lambda^{T}df_{t_0}\,\overline{g_{t_0}}\) and \(\Lambda^{T}f_{t_0}\,\overline{dg_{t_0}}\) are
integrable on \(Q\), and
\[
  t \mapsto \int_Q \Lambda^{T}f_t\,\overline{g_t}\,d\mu
\]
has derivative
\(\int_Q \Lambda^{T}df_{t_0}\,\overline{g_{t_0}}\,d\mu + \int_Q \Lambda^{T}f_{t_0}\,\overline{dg_{t_0}}\,d\mu\)
at \(t_0\).

## Proof

The constant \(c\) is the maximum of the constants of the weighted pairing bound
`exists_normOneTruncation_weightedPairing_le` (module
`Langlands.Global.ArthurTruncationWeightedPairingBound`) and of the measurability part of
`truncationSelfAdjoint`. Applied to the single parameter \(T\), the weighted bound gives a
finite set of norm-one differential operators and a constant such that
\(|\Lambda^{T}a(x)\,\overline{b(x)}|\) is bounded uniformly in \(x\) by a constant determined by
growth bounds of \(a\) under these operators with exponent \(p\) and the growth bound of
\(b\) with exponent \(n\) (the restriction to \(G(\mathbb A)^1\) is matched by
`normOneTruncation_restrict`). With the uniform constants \(B\) and \(C\) this gives one
bound \(M\) for the three kernels for all \(t \in S\).

The kernels are measurable on \(Q\): the truncation of a continuous left
\(G(F)\)-invariant function is measurable and left \(G(F)\)-invariant, so the product descends
to the quotient (`LeftCosetSpace.measurable_out_of_invariant_complex`). The quotient has finite
volume (`isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive`), so bounded
measurable kernels are integrable.

Pointwise, \(t \mapsto \Lambda^{T}f_t(x)\) has derivative \(\Lambda^{T}df_t(x)\)
(`hasDerivAt_truncation_of_continuousOn`, applied on a smaller ball inside \(S\)), and
conjugation is real linear, so the product rule gives the derivative
\(\Lambda^{T}df_t\,\overline{g_t} + \Lambda^{T}f_t\,\overline{dg_t}\) of the kernel. This is
bounded by \(2M\) for \(t \in S\), a constant integrable on \(Q\). Differentiation under the
integral (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) and additivity of the integral
give the stated derivative.

## Provenance

The bound comes from rapid decay of truncated functions, J. Arthur, *An introduction to the
trace formula*, Clay Math. Proc. 4 (2005), Proposition 13.2(b), printed p. 71, following
Lemma 1.4 of J. Arthur, *A trace formula for reductive groups II*, Compositio Math. 40
(1980), pp. 95–97; the module uses it in the form of the weighted estimate of
`Langlands.Global.ArthurTruncationWeightedPairingBound`. Differentiation under the integral is
the dominated convergence theorem for derivatives. The statement is an internal step toward
the adjointness of the centre of the Levi enveloping algebra for Lapid's regularized
integral: it differentiates the truncated pairing along a one-parameter family of
translates.
