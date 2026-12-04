# Compact averaging of the fixed-displacement Levi kernels

The module `Langlands.Global.AdelicRelativeGammaCompactKernel` shows that the
fixed-displacement Levi kernels are jointly integrable in the compact variable and the
quotient variable once every compact slice is integrable.

Throughout, \(G\) is connected reductive over a number field \(F\) with a maximal split
torus, a generic cocharacter \(\nu\), relative root reflection data \(D\), a compact
subgroup \(K\) in good position for the minimal parabolic (`IsIwasawaCompact`) with Haar
probability \(dk\), and a bijective real-linear restriction
\(X_F(P_0)\otimes\mathbb R\to X_F(T)\otimes\mathbb R\). For sets of simple roots
\(R\subseteq P\) with \(Q_R\le Q_P\), \(\Gamma_R^1\) and \(\mu_R\) are the rational norm-one
parabolic subgroup of the lower parabolic of \(M_P\) and the Haar quotient measure on
\(\Gamma_R^1\backslash M_P(\mathbb A)^1\). A function is automorphic on \(Q_P\) when it
satisfies `IsAutomorphicOn` for \(Q_P\), the infinite part of \(K\), a matrix
representation \(\rho\) and smoothness of some relative dimension.

## Statements

`relativeLeviHaarQuotient_sFinite`. The measure \(\mu_R\) is s-finite.

`relativeTruncation_mul_compact`. For \(k\in K\),
\(\Lambda^{T,R}\varphi(xk)=\Lambda^{T,R}(\varphi(\,\cdot\,k))(x)\).

`integrable_compact_relativePairing_of_fibres`. Let \(dy\) be an s-finite measure on
\(Y\), \(K\) maximal compact, \(P\) simple and \(R\subseteq P\). Let \(\varphi,\psi\) be
automorphic on \(Q_P\), \(x:Y\to G(\mathbb A)\) and \(W:Y\to\mathbb C\) arbitrary. If for
every \(k\in K\) the function
\(y\mapsto\Lambda^{T,R}\varphi(x(y)k)\,W(y)\,\overline{\psi(x(y)k)}\) is
\(dy\)-integrable, then \((k,y)\mapsto\) the same expression is integrable for
\(dk\otimes dy\).

`integrable_relativeLeviGammaKernel_compact`. Let \(K\) be maximal compact,
\(Q_R\le Q_P\), \(P\) simple, \(R\subseteq P\), \(T\) and \(X\) fixed, and \(\varphi,\psi\)
automorphic on \(Q_P\). If for every \(g\in K\) the kernel
`relativeLeviGammaTranslateKernel` \(R\), \(P\), \(T\), \(\varphi\), \(\psi\), \(g\), \(1\),
\(X\) is \(\mu_R\)-integrable, then \((g,q)\mapsto\) that kernel at \(g\) and the
representative of \(q\) is integrable for \(dk\otimes\mu_R\).

## Proof

Right translation by \(k\in K\) preserves the height (\(K\) is in good position) and
commutes with constant terms, which gives `relativeTruncation_mul_compact` term by term.

For the fibre criterion, an automorphic form is \(K\)-finite. So
\(\varphi(\,\cdot\,k)=\sum_j a_j(k)\varphi(\,\cdot\,k_j)\) with continuous coefficients
\(a_j\), and likewise for \(\psi\) with coefficients \(b_l\)
(`exists_maximalCompact_rightTranslate_decomposition`). Relative truncation is linear on
such combinations (`relativeTruncation_linearCombination`, using unipotent invariance
from `isLeftInvariantUnder_unipotent_of_isAutomorphicOn`). So the integrand at \(k\) is
\(\sum_{j,l}a_j(k)\overline{b_l(k)}C_{jl}\) with fixed functions \(C_{jl}\) of \(y\). It lies
in a finite-dimensional space and is continuous in \(k\). The Library theorem
`integrable_compactProduct_of_ae_fibres` then gives joint integrability.

For the kernel, `relativeLeviGammaTranslateKernel_one` and the right
\(K\)-invariance of the height write it as
\(\Lambda^{T,R}\varphi(xg)\,W\,\overline{\psi(xg)}\) with
\(W(q)=\Gamma_R'^P(H_0(x_q)-T,X)\) independent of \(g\). The fibre criterion applies.

## Provenance

The compact variable is the one in the regularized Levi integral over
\(K\times M_Q(F)\backslash M_Q(\mathbb A)^1\) of
`Langlands.Global.AdelicLeviRegularizedPairingCentreAdjointStatement`. The finite
\(K\)-span used in the proof comes from the finiteness conditions in `IsAutomorphicOn`,
as for automorphic forms in the sense of [E. Lapid, *On Arthur's asymptotic inner
product formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011), §2,
p. 311](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=320), which
follows Arthur's conventions.
