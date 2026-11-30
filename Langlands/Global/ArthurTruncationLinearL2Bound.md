# `L²` bounds of truncations that are linear in derivative bounds

The module `Langlands.Global.ArthurTruncationLinearL2Bound` proves two results on Arthur's
truncation `normOneTruncation` on \(G(\mathbb A)^1\) for compact Iwasawa data \(K\) with
\(P_0(\mathbb A)K = G(\mathbb A)\).

## Differences

`Langlands.Global.ArthurTruncation.normOneTruncation_sub`: for two continuous functions \(f, g\)
on \(G(\mathbb A)\), left invariant under \(G(F)\), and every \(x \in G(\mathbb A)^1\),
\[
  \Lambda^T (f - g)(x) = \Lambda^T f(x) - \Lambda^T g(x),
\]
where \(\Lambda^T\) is applied to the restrictions to \(G(\mathbb A)^1\).

*Proof.* `normOneTruncation_finsetSum` applied to the two functions \(f\) and \(-g\) gives
additivity, and `normOneTruncation_restrict` with `truncation_const_mul` gives
\(\Lambda^T(-g) = -\Lambda^T g\).

## The linear `L²` bound

`Langlands.Global.ArthurTruncation.exists_normOneTruncation_eLpNorm_le` fixes, besides the group
data, an archimedean norm-one Lie atlas, a closed matrix realization of positive size with height
\(H\), and a Haar measure \(\mu_1\) on \(G(\mathbb A)^1\); \(\mu_Q\) is the induced measure on
\(G(F)\backslash G(\mathbb A)^1\). It states: there is a threshold \(c\) such that for

- every set \(U\) of truncation parameters with \(c < \beta(T)\) for all \(T \in U\) and all simple
  roots \(\beta\), on which every simple root has bounded absolute value,
- every compact open subgroup \(K_0\) of \(G(\mathbb A_f)\), and
- every real exponent \(p\),

there are a finite set `ops` of norm-one differential operators and a constant \(A \ge 0\) with
the following property. Let \(\varphi\) be a smooth function on \(G(\mathbb A)^1\) of level
\(K_0\), left invariant under \(G(F)\) (`IsNormOneCr` of order \(\infty\)), and let
\(B_X \ge 0\), \(X \in\) `ops`, be constants with
\(|X\varphi(y)| \le B_X H(y)^p\) for all \(y\). Then for every \(T \in U\) the function
\(q \mapsto \Lambda^T\varphi(q)\) on the quotient (evaluated at a representative) is in
\(L^2(\mu_Q)\) and
\[
  \|\Lambda^T \varphi\|_{L^2(\mu_Q)} \le A \sum_{X \in \mathrm{ops}} B_X .
\]

The threshold depends only on the data fixed in the first sentence, and `ops` and \(A\) do not depend on \(\varphi\)
or on the constants \(B_X\). The bound is linear in the derivative bounds. Applied to a difference
\(\varphi_1 - \varphi_2\), it bounds the \(L^2\) distance of the truncations by derivative bounds
of the difference.

*Proof.* The threshold is the maximum of the thresholds of `normOneFamilyEstimateOn` (module
`Langlands.Global.ArthurNormOneFamilyEstimateOnProof`, which proves
`NormOneFamilyEstimateOnStatement`) and of `truncationSelfAdjoint`. For given \(U\), \(K_0\) and
\(p\), the family estimate on \(U\) with decay exponent \(1\), growth exponent
\(n_0 = \lceil p\rceil_+ + 1\) and the Siegel set of `iwasawaSiegelCovering` supplies an order,
the set `ops` and a constant \(B\). Applied to a one-point measure space it bounds
\(H(x)\,|\Lambda^T\varphi(x)|\) on the Siegel set by
\(B \sup_y H(y)^{-n_0} \sum_{X} |X\varphi(y)|\). The derivative bounds and a positive lower bound
\(c_0\) of \(H\) bound this supremum by \(c_0^{\,p-n_0} \sum_X B_X\), since \(p - n_0 \le 0\);
dividing by \(c_0 \le H(x)\) gives
\(|\Lambda^T\varphi(x)| \le A_0 \sum_X B_X\) with \(A_0 = B c_0^{\,p-n_0}/c_0\). The
preservation clause of `truncationSelfAdjoint` gives measurability and left rational invariance
of \(\Lambda^T\varphi\) through `normOneTruncation_locallyBounded`, and the Siegel covering
extends the bound to all of \(G(\mathbb A)^1\). The function descends to the quotient by
`measurable_out_of_invariant_complex`. Uniqueness of Haar measure and
`isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive` show that \(\mu_Q\) is
finite. A function bounded by \(M\) has \(L^2\) norm at most \(\mu_Q(\text{quotient})^{1/2} M\),
so \(A = \mu_Q(\text{quotient})^{1/2} A_0\).

## Mathematical provenance

The estimate is Arthur's Lemma 1.4 (1980) in the form of Proposition 13.2(b), equations
(13.5)–(13.6) (2005), with constants common to a root-bounded set of truncation parameters. The
linear dependence on the derivative bounds, the evaluation at one function through a one-point
measure space and the passage to the finite-volume quotient are derived from it here.

- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*
  (1980), `arthur-1980-trace-formula-reductive-groups-II`, Lemma 1.4, printed pp. 95–97
  (PDF pp. 10–12). SHA-256 `12f250ae40730909b8cc1e9c0d679840fd0e57676f2772800f8688c125b6440f`.
- J. Arthur, *An introduction to the trace formula* (2005),
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, Proposition 13.2(b), printed
  pp. 71–72 (PDF pp. 83–84).
  SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
