# Gauss sum expansion of the rank-two finite Whittaker expression

Theorem II.3.3 of *Metaplectic forms* (p. 134) expresses the finite Whittaker expression \(\psi_{\mathfrak A}(\omega,h)\) of the rank-two example of §II.3 by the Dirichlet series of Gauss sums. For \(h\in H_k^*\), \(X=p(h)^\alpha\) and \(\omega\in\Omega_\varepsilon(\mathfrak A)\) it states

\[
\psi_{\mathfrak A}(\omega,h)=[U(\mathfrak A):U_n(\mathfrak A)]\,N(\mathfrak A)^{-1}\,|D_k|^{-1/2}\,({}^{w_0}\omega\mu)_\infty(h)^{-1}\,\psi_{\mathfrak A}^{0}(\omega^{(1)},\varepsilon^{-1},X)
\]

if \(X\in\mathfrak A^{-1}\mathfrak D^{-1}\), and \(\psi_{\mathfrak A}(\omega,h)=0\) otherwise. Here \(\omega^{(1)}\) is the quasicharacter \((c_v)_v\mapsto\prod_{v\in S_\infty(\mathfrak A)}\omega_v\mu_v\bigl(s_v(\operatorname{diag}(c_v^{-1},c_v))\bigr)\) of p. 131. The setting is that of pp. 128–129. The field \(k\) is totally imaginary and contains the \(n\)-th roots of unity. The ideal \(\mathfrak A\) is a nonzero integral ideal, \(S=S(\mathfrak A)\) is its support, and the places dividing \(n\) lie in \(S\). On p. 128 the source also requires \(1+\mathfrak A\mathcal O_v\subseteq(k_v^\times)^n\) at every \(v\in S\), before it introduces the lifts of the principal congruence subgroups used for the test sections on p. 129. The ring of \(S\)-integers is principal, and \(e_0\) is the additive character with conductor \(\mathcal O_v\) outside \(S\).

## The support condition

`IsKPRankTwoGaussArgument ψ 𝔄 X` expresses \(X\in\mathfrak A^{-1}\mathfrak D(e_0)^{-1}\) for a nonzero ideal \(\mathfrak A\), where \(\psi\) plays the role of \(e_0\). At each finite place \(v\) it requires \(\psi_v\) to be trivial on \(X\mathfrak A\mathcal O_v\), tested on the elements of \(\mathfrak A\) times local integers. This is the local form of the product ideal because \(\mathfrak D(e_0)^{-1}\mathcal O_v\) is the largest \(\mathcal O_v\)-lattice on which \(e_{0,v}\) is trivial. Lemma II.3.4 a) on p. 135 states the support at \(v\in S\) in the same local form, as the bound \(|p(h_v)^\alpha|_v\le|\mathfrak A^{-1}\mathfrak D^{-1}|_v\). For \(\mathfrak A=0\) the condition holds for every \(X\).

## The predicate on supplied data

`HasKPRankTwoWhittakerGaussExpansion` is a condition on supplied data. It takes a cocycle datum `D` for the rank-two cover with a rational lift `σ`, a primitive \(n\)-th root of unity witness `hζ`, a character `ε` of \(\mu_n(K)\), an additive character `ψ`, an ideal `𝔄`, a finite set `S` and the diagonal entries `t` of the translate, with \(X=t_0/t_1\). It also takes the inputs of `kpRankTwoFiniteWhittakerCoefficient`: a Hecke character `χ`, an archimedean weight `infiniteWeight` and local factors `localIntegral`. The remaining inputs are a unit `weylInfiniteWeight`, a quasicharacter `φ : KPGaussSeriesCharacter K S n` and a Hecke extension `χφ` of `φ`. Let \(\Psi\) be `kpRankTwoFiniteWhittakerCoefficient D σ χ infiniteWeight localIntegral`. The predicate asserts two things:

- if `IsKPRankTwoGaussArgument ψ 𝔄 X` holds, then \(X\) is an \(S\)-integer, and for every representative family `T` the value \(\Psi\) equals \([U(\mathfrak A):U_n(\mathfrak A)]\,N(\mathfrak A)^{-1}\,|D_K|^{-1/2}\) times the inverse of `weylInfiniteWeight` times `kpGaussDirichletSeries hζ ε⁻¹ ψ X φ T χφ`;
- otherwise \(\Psi=0\).

The index is that of `kpGaussModulusUnits S n` in the units of the ring of \(S\)-integers.

The translate enters \(\Psi\) only through the supplied `infiniteWeight` and `localIntegral`, and the predicate does not test that these belong to the translate with entries `t`. Likewise it does not test any relation between `D`, `σ`, `χ`, `φ`, `ε` and `weylInfiniteWeight`.

## Source specialization

The source data of Theorem II.3.3 are the following.

- `K`, `𝔄`, `S` and `ψ` are as in the setting above. In particular \(\mathfrak A\ne0\), \(S\) is the support of \(\mathfrak A\), \(1+\mathfrak A\mathcal O_v\subseteq(K_v^\times)^n\) at every \(v\in S\), and `ψ` satisfies `IsKPRankTwoGaussAdditiveCharacter ψ S`. For the levels `L` of \(\mathfrak A\), the consequence of the principal-unit condition for diagonal matrices is `IsKPRankTwoWhittakerPowerLevel D S L`.
- `D` is the adelic Kazhdan–Patterson cocycle datum of the rank-two cover at \(c=0\), `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 …`, with its local congruence splittings. The lift `σ` is its rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 …`. These are the datum and lift of `KPRankTwoWhittakerExtensionStatement`.
- `ε` is the injective character of \(\mu_n(K)\) for which \(\omega\) is \(\varepsilon\)-genuine. The inducing quasicharacter \(\omega\) satisfies `IsKPRankTwoWhittakerCharacter D L σ ε ω`, that is \(\omega\in\Omega_\varepsilon(\mathfrak A)\cap\Omega\). Its extension \(\omega_*\) to the inducing torus satisfies `IsKPRankTwoWhittakerExtension D L σ ω ωStar`.
- The finite local sections \(f^0_{*,v}\) of p. 129 lie in the local induced spaces of \(\omega_*\) and satisfy `IsKPRankTwoWhittakerTestFamily D U L w₀ F`, for the lifted unipotent family `U` and the lifts `w₀` of the longest Weyl element at the places of \(S\). That interface records their level invariance, support and normalization, and the equivariance under the inducing torus is a further condition of the source. Then `localIntegral η v` is the local integral \(G_v(\omega_*,\eta_v,h_v)\), given by `kpRankTwoWhittakerLocalJacquetIntegral` of the section at \(v\) with \(\eta\), \(w_0\) and the translate \(h\). Its additive Haar measure is self-dual for \(e_{0,v}\) (p. 135). Next, `infiniteWeight` is the archimedean weight \((\omega_\infty\mu_\infty)(\eta)\) and `χ` is the root-power Hecke character \(\omega_\alpha^n\) of p. 130.
- `weylInfiniteWeight` is \(({}^{w_0}\omega\mu)_\infty(h)\), `φ` is \(\omega^{(1)}\) and `χφ` is its Hecke extension \(\varphi_1^n\).

In this specialization the predicate is the identity of Theorem II.3.3 at \(c=0\).

## Conditions on the two evaluations

Both sides are evaluations of Lean definitions on the supplied data, and the predicate compares them as complex numbers. The comparison is the source identity only in the domain where both definitions give their source values.

- The left side `kpRankTwoFiniteWhittakerCoefficient` is the convergent pre-residue expression \(\Psi_f\) of p. 130. Its value is the source value when the local Bochner integrals are integrable, the infinite products over the finite places and the sum over the cosets of \(H^*_{n,K}\backslash H^*_K\) converge, and the sum does not depend on the coset representatives. Its finite \(L\)-factor is the reciprocal of `HeckeEulerProduct.inverseEulerProduct χ 1`, built from the Euler product itself, so it is \(L_f(\|\cdot\|_{\mathbb A}\omega_\alpha^n)\) only where that product converges.
- The right side `kpGaussDirichletSeries` gives \(\psi_{\mathfrak A}^{0}\) when the restricted Gauss sums do not depend on the representatives or on the modulus within its class, the terms are summable, and the continued finite \(L\)-function of \((\varphi_1^n)^{-1}\) is regular at \(1-n\). Its finite factor \(L_f(1-n,(\varphi_1^n)^{-1})\) is the factor \(L_f(\|\cdot\|_{\mathbb A}\,\omega_\alpha^n)\) by which the proof of Theorem II.3.3 on pp. 139–140 normalizes \(\psi_{\mathfrak A}^{0}(\omega^{(1)},\varepsilon^{-1},X)\). With the factor \(L_f(1,\varphi_1^n)\) printed on p. 131 the identity would fail by the ratio of the two finite \(L\)-functions; the page of `kpGaussDirichletSeries` compares them.

## References

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984): §II.3, pp. 128–131 (PDF pp. 95–98), the setting, the finite Whittaker expression, \(\omega^{(1)}\) and the Gauss series; Theorem II.3.3, p. 134 (PDF p. 101), and its proof on pp. 139–140 (PDF pp. 106–107), the finite \(L\)-factor; Lemma II.3.4, p. 135 (PDF p. 102), the local additive conductor bound. [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
