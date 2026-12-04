# The constant coefficient of a compact-averaged lower Levi term

The module `Langlands.Global.AdelicNormOneLeviPairingContinuation` shows, for one lower
parabolic, that the compact-averaged fixed-displacement integral differs from the value
at zero of the continued twisted norm-one Levi integral by a polynomial exponential with
proper intermediate exponents.

Throughout, \(G\) is connected reductive over a number field \(F\) with a maximal split
torus, a generic cocharacter \(\nu\), relative root reflection data \(D\), a compact
subgroup \(K\) in good position for the minimal parabolic with Haar probability \(dk\),
and a bijective real-linear restriction
\(X_F(P_0)\otimes\mathbb R\to X_F(T)\otimes\mathbb R\). For sets of simple roots
\(R\subseteq P\) with \(Q_R\le Q_P\), \(\Gamma_R^1\) and \(\mu_R\) are as in
`Langlands.Global.AdelicRelativeGammaShellProfile`, \(v=\) `splitCoordinateVector R P`,
and \(e_{\lambda,\lambda'}\) is `relativeGammaPairExponent`.

## Definition

`RelativeGammaShellConvergence hRP hPs λ λ' ω`: for all \(j,j'\) and
\(\alpha\in P\setminus R\),
\(\operatorname{Re}(e_{\lambda_j,\lambda'_{j'}}+\omega)(v(c_\alpha))>0\), where \(c_\alpha\)
is the all-root cone direction of \(\alpha\)
(`coneEquiv (mixed_bijective …) univ (bvec α)`).

## Statement

`exists_relativeGammaShellContinuation`. Let \(K\) be maximal compact, \(\rho\) a closed
matrix embedding of \(G\), \(G\) smooth of relative dimension \(d\), \(Q_R\le Q_P\), \(P\)
simple and \(R\subseteq P\). There is \(c_0\in\mathbb R\) with the following property. Let
\(\varphi,\psi\) be automorphic on \(Q_P\) (`IsAutomorphicOn` for the infinite part of
\(K\) and \(\rho\)), and let \(T\) satisfy \(\alpha(T)>c_0\) for all simple \(\alpha\). Let
\(\lambda_j\), \(\lambda'_{j'}\) be complex character parameters of \(P_R\) and
\(f_j\), \(f'_{j'}\) functions with `HasPolynomialOrbit` for \(Q_R\), their label and
degree \(n\), with \(\varphi_{Q_R}=\sum_jf_j\), \(\psi_{Q_R}=\sum_{j'}f'_{j'}\), and with
`HasRegularRelativePairLabels` relative to \(P\). Write
\[
  \Gamma_X(g,m)=\text{relativeLeviGammaTranslateKernel}(R,P,T,\varphi,\psi,g,1,X)(m),\qquad
  \tau_\omega(g,m)=\text{leviPairingKernel}(R,P,T,\omega,\varphi,\psi)(\iota_P(m),g).
\]
Assume that \(q\mapsto\Gamma_X(g,m_q)\) is \(\mu_R\)-integrable for all \(X\) and
\(g\in K\). Then there are a function \(C\) of \(\omega\) and a set \(U\) such that

1. \(C\) is meromorphic in coordinates on \(U\) and \(0\in U\);
2. for every \(\omega\) with `RelativeGammaShellConvergence` for which \(\tau_\omega\) is
   integrable on \(K\times\Gamma_R^1\backslash M_P(\mathbb A)^1\) for \(dk\otimes\mu_R\),
   its integral is \(C(\omega)\);
3. there is \(b\) such that
   \(X\mapsto\int\Gamma_X\,d(dk\otimes\mu_R)-C(0)\) lies in `IsPolyExpWithin` for the set
   `properRelativeGammaExponents` and the bound \(b\).

## Proof

The constant \(c_0\) is that of `exists_relativeGammaShellTwistFibre_eq`. The shell
integration formula `relativeGammaShellIntegration`, with \(\Omega=K\), gives one
positive scalar \(c\) for both kernels. For \(\Gamma_X\), the profile is
`relativeGammaSplitProfile` times \(\Gamma_R'^P(v(x)-T,X)\)
(`relativeGammaShellKernelProfile_one`). Joint integrability on \(K\times\) quotient
comes from `integrable_relativeLeviGammaKernel_compact`. The split profiles lie in one
polynomial-exponential space with exponents \(e_{j,j'}\circ v\) and degree \(2n\)
(`relativeGammaSplitProfile_mem_polyExpSpace`), and these exponents do not vanish on
the cone directions (`relativeGammaPairExponent_ne_zero_on_allRoot`).
`integratedRelativeGammaContinuation` then gives a meromorphic \(C_0\), regular at
\(0\), that equals the twisted split integral on the convergence region. It also gives the
polynomial-exponential form of the \(\Gamma'\) integral minus \(C_0(0)\), with exponents
indexed by proper subsets of the edges. Set \(C=c\,C_0\).

For the twisted kernel, the twist depends only on the split coordinate
(\(H_R(v(x))=v(x)\), \(H_P(v(x))=0\)), and \(\tau_\omega\) is invariant under
\(\Gamma_R^1\) (`leviPairingKernel_rational_mul`). The shell formula and
`exists_relativeGammaShellTwistFibre_eq`, integrated over the remaining variables by
Fubini, identify its integral with \(c\) times the twisted split integral. The exponent
sets match `properRelativeGammaExponents` through `properRelativeGamma_union_image`.

## Provenance

This is the coefficient comparison for one summand of Lapid's twisted integral: the
value at \(\omega=0\) of the meromorphic continuation is the constant term of the
polynomial exponential in the truncation parameter, [E. Lapid, *On Arthur's asymptotic
inner product formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011),
§5.2, p. 320](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=329). The
reduction to fixed-displacement kernels with the cutoff \(\Gamma'\) follows the truncated
period identity of [H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic
forms*, J. Amer. Math. Soc. 12 (1999), §7, equation (26) and the integration that
follows it, pp. 194–195](https://www.math.columbia.edu/~hj/S0894-0347-99-00279-9.pdf#page=22).
