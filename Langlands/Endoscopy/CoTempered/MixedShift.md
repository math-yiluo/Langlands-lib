# The component comparison of Lemma 7.6.2 and the end of case (c)

`MixedShiftStatement` is Lemma 7.6.2 in the same-type case, followed by the final inductive step of case (c) of (⋆) in §7.6. It is conditional on `MixedReplacementStatement`, `MixedGammaStatement`, `InitialZetaStatement`, `RawZetaStatement` and `JacquetZetaStatement`. Write $X$ for the original data with member $\pi$, $D'$ for the smaller mixed data with member $\pi'$, and $C$ for the string of Lemma 7.2.3(1)–(3) in case (4c) (`StarChain.CaseC`). Write $\rho_{\mathrm{GL}}$ for the class `X.block`, $n=2\alpha+1$ for the GL length `X.D.b`, $\rho_1$ for `C.ρ`, $d=2x+1$ for `C.d` and $t=2y+1$ for `C.t`.

## The tempered data

`MixedShift.Data X C` collects the tempered representations of the proof of Lemma 7.6.2 in a `DerivativeSystem` satisfying `Criterion` (Theorem C.4.3 at full multiplicity).

* `σ` is $\hat\pi_0$, with parameter `X.φ₀`. By `values` the values of $\pi_0$ are `correction` times its generator values (Lemma 7.1.2).
* `mark` is a `JacquetMark`: a setting of Lemma 7.1.3 over $\hat\pi_0$ with a highly non-tempered summand $\hat\pi$ whose value at $(\rho_{\mathrm{GL}},n)$ is $\langle s_u,\pi\rangle_\psi$ = `X.D.ambientValue`.
* `σ'` is $\sigma_0'$ of §7.6. Its parameter is the base of `MixedShift.replacement`, the replacement `StarChain.mixed` with GL block $(\rho_{\mathrm{GL}},n)$. That replacement removes $m-1$ blocks of length $d$ and the block of length $t$ and adds $m-2$ blocks of length $d-2$, where $m$ is the multiplicity of $(\rho_1,d)$. Its character is `JacquetBlocks.shifted`: $\langle e(\rho_1,e,1),\sigma_0'\rangle=\langle e(\rho_1,e+2,1),\hat\pi_0\rangle$ for $d\le e\le t-2$ with $e\equiv d \bmod 2$, and the other generator values are those of $\hat\pi_0$. These are the conclusions of `MixedCharacterStatement`.
* `τ` is the tempered label of the Aubert dual $\hat\pi'$ of $\pi'$. It has the parameter of $\sigma_0'$ plus two blocks $(\rho_{\mathrm{GL}},n)$, and its character restricts to that of $\sigma_0'$ (`restrict`). In the paper, $\Delta([-(x-1),x]_{\rho_1})\times\hat\pi_{\mathrm{GL}}\rtimes\sigma_0'$ surjects onto $I_{P'}(\hat\pi'_{M'})$, and `τ` is the tempered constituent of $\hat\pi_{\mathrm{GL}}\rtimes\sigma_0'$ that carries $\hat\pi'$. The number `MixedShift.Data.value`, the generator value of `τ` at $(\rho_{\mathrm{GL}},n)$, is $\langle\widehat{s_u},\hat\pi'\rangle_{\widehat\psi'}$.

The remaining fields are conditions on Jacquet modules of `τ`, written with `DerivativeSystem.chain`. They are not derived here.

* `endpoint`: if $\rho_{\mathrm{GL}}=\rho_1$ and $t=d\le n$, the $(n-d)/2$ highest derivatives lower $(\rho_1,n)$ to $(\rho_1,d)$, and the following highest derivative at $d$ vanishes. At this endpoint every block $(\rho_1,d)$ has left $\sigma_0'$. The neighbour of the GL block is then the mixed block $\rho_1\boxtimes S_2\boxtimes S_{2x}$, not a block of $\sigma_0'$.
* `upper`: if the smallest length $d_+\ge n$ over $\rho_{\mathrm{GL}}$ in $\sigma_0'$ exceeds $n$, a nonzero chain of $(d_+-n)/2$ derivatives from $d_+$ for $\sigma_0'$ is nonzero for `τ`. This is the input `Setting.Inputs.upper` of Lemma 7.1.3 for $\hat\pi_{\mathrm{GL}}\rtimes\sigma_0'$.
* `lower`: outside the case of `endpoint`, if every length over $\rho_{\mathrm{GL}}$ in $\sigma_0'$ is below $n$, the chain from $n$ down to the largest such length $d_-$ (the formal length $0$ if there is none) is nonzero for `τ`, as in `Setting.Inputs.lower`.
* `choice`: if $n$ is odd and $\sigma_0'$ has no block over $\rho_{\mathrm{GL}}$, the generator values of `τ` and of $\hat\pi$ at $(\rho_{\mathrm{GL}},n)$ agree. In this case Lemma 7.1.3 gives two highly non-tempered summands with the two signs, and the condition says that the choice of Definition 6.4.1 is the same for $\hat\pi'$ and for $\hat\pi$.

`MixedShift.Data.rankSign` is the correction of Lemma 7.1.2 at $(\rho_{\mathrm{GL}},n)$ on the infinitesimal blocks of $\widehat\psi'$: the diagonal restriction of the base together with the mixed block. It stands for $(-1)^{r(\widehat\psi')-r(\widehat\psi'_+)-r(\widehat\psi'_-)}$.

## The statement

Write $R$ for `MixedCross.ratio` of the A-parameter `H.A` of the mixed block against the swap of the GL block, from the expansion `H : MixedGamma.Expansion X C D'`. Assume Corollary 4.5.3 for $\widehat\psi'$ in the form

$$\mathrm{rankSign}\cdot R(z)\to\frac{\langle s_u,\pi'\rangle_{\psi'}}{\langle\widehat{s_u},\hat\pi'\rangle_{\widehat\psi'}}=\frac{\texttt{D'.ambientValue}}{\texttt{value}}\qquad(z\to0).$$

Assume also that $D'$ has the GL length $n$ and the residual value of $X$, and that `D'.ambientValue` squares to $1$. The conclusions are:

1. $R$ extends to zero with value `jacquetSign X.block C.ρ X.D.b C.d C.t` $\cdot\,\langle s_u,\pi'\rangle_{\psi'}/\langle s_u,\pi\rangle_\psi$. Here `jacquetSign` is $-1$ exactly when $\rho_{\mathrm{GL}}\cong\rho_1$, $x\le\alpha<y$ and $\alpha\equiv x\bmod\mathbb Z$. Since $R$ is the inverse of the gamma quotient of Lemma 7.6.2, this is the identity of that lemma.
2. (⋆) for $D'$ (`StarData.Equation`) implies (⋆) for $X$.

## Mathematical route

The paper's proof reduces Lemma 7.6.2 to the identity

$$\langle\widehat{s_u},\hat\pi'\rangle_{\widehat\psi'}=\mathrm{jacquetSign}\cdot\langle\widehat{s_u},\hat\pi\rangle_\phi .$$

Corollary 4.4.5 for $\phi=\widehat\psi$, in the form of `JacquetMark.marked` and `Setting.pairing`, writes $\langle s_u,\pi\rangle_\psi$ as `correction` times the generator value of $\hat\pi$. The last conjunct of `MixedReplacementStatement` identifies `rankSign` with the same correction. This is the paper's equality of the two rank signs. Then the identity above follows case by case.

* If $(\rho_{\mathrm{GL}},n)$ is a block of $\sigma_0'$, `restrict` and the character of $\sigma_0'$ give the value. For $\rho_{\mathrm{GL}}=\rho_1$ with $d\le n\le t-2$ and $n\equiv d$ it is $\langle e(\rho_1,n+2,1),\hat\pi_0\rangle=-\langle e(\rho_1,n,1),\hat\pi_0\rangle$ by `StarChain.signs`. This is the computation displayed in the paper. Otherwise the generator values of $\sigma_0'$ and $\hat\pi_0$ at the block agree.
* At the coincident endpoint, `endpoint` with Theorem C.4.3 (`Criterion.deriv_eq_none_iff`) gives the value $-\langle e(\rho_1,d-2,1),\hat\pi_0\rangle$, or $-1$ for $d=2$. By (4c) this is $\langle e(\rho_1,d,1),\hat\pi_0\rangle$, which Lemma 7.1.3 gives for $\hat\pi$. Here `jacquetSign` is $1$.
* In the remaining cases, the argument of Lemma 7.1.3 runs over $\sigma_0'$ with `upper`, `lower` and `choice`. The neighbours of $n$ over $\rho_{\mathrm{GL}}$ carry the same values in $\sigma_0'$ and in $\hat\pi_0$: the blocks below $d$ are unchanged, and when $n\ge t>d$ the top block $t-2$ of $\sigma_0'$ carries the value of the block $t$ of $\hat\pi_0$. This is the paper's "the same proof of Lemma 7.1.3 works".

For the second conclusion, `MixedGammaStatement` writes the ratio of $X$ as `jacquetProduct` times the ratio of $D'$ times $R$. `JacquetZetaStatement` evaluates `jacquetProduct` at zero as `jacquetSign`. Both ambient values square to $1$, so the value of (⋆) for $D'$ turns into the value for $X$.

## Scope

The statement covers the case where $\psi_{\mathrm{GL}}$ has the same type as $\psi_0$, the type required by `Setting.parity`. It does not cover the last sentence of Lemma 7.6.2, $\langle s_u,\pi\rangle_\psi=\langle s_u,\pi'\rangle_{\psi'}=1$ in the other case; that case is `MixedOppositeStatement` (module `MixedOpposite`). It does not construct $\sigma_0'$, `τ` or the expansion `H`. It does not prove Corollary 4.5.3 for $\widehat\psi'$ or the Jacquet conditions on `τ`; all of these enter as data or hypotheses.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See Lemma 7.6.2 and its proof (p. 135), the definition of $\sigma_0'$ and $\hat\pi_0'$ in §7.6 (p. 132), Lemma 7.1.3, Corollaries 4.4.5 and 4.5.3, Definition 6.4.1, Theorem C.4.3, and the completion of case (c) on pp. 136–137.
