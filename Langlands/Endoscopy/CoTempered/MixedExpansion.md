# The tensor presentations in case (c)

`MixedExpansionStatement` gives the existence of `MixedGamma.Expansion` (module `MixedGamma`) for the original data $X$ and the smaller mixed data $D'$ of case (c) of Lemma 7.2.3, from tensor presentations of the parameters involved. Like `JacquetExpansionStatement` in case (a), it assumes `InitialTensorStatement`, `WeilSpectrumStatement`, `JacquetBlockStatement` and `SegmentZetaStatement`. The expansion it produces has the mixed block of the presentations: `H.k = M.k`, and `H.A` equals `M.A` as a heterogeneous equality, because the two blocks live in types indexed by their dimensions.

## Setting

Let $C$ be the chosen chain with Weil label $\rho_1$ (`C.ρ`), endpoints $d$ (`C.d`) and $t$ (`C.t`), initial multiplicity $m$ (`C.m`), and let $k=(t-d)/2$. In case (c) the smaller A-parameter $\psi_0'$ replaces $m-1$ blocks $\rho_1\boxtimes S_1\boxtimes S_d$ and the block $\rho_1\boxtimes S_1\boxtimes S_t$ by $m-2$ blocks $\rho_1\boxtimes S_1\boxtimes S_{d-2}$ and the mixed block $\rho_1\boxtimes S_2\boxtimes S_{d-1}$. The L-parameter associated with the mixed block has Deligne length two, so the presentation of $\psi_0'$ is given on an explicit multiset of twisted blocks (`InitialFamilyShape`), not through `JacquetGamma.Family`.

## Definitions

* `MixedGamma.mixedStrings a l` is the associated L-parameter of $a\boxtimes S_2\boxtimes S_l$: the $l$ blocks $a\,|\cdot|^{(l-1-2i)/2}\boxtimes S_2$, $0\le i<l$, recorded as triples (Weil label, doubled twist $l-1-2i$, Deligne length $2$). The twists are in descending order, as in `initialStrings`.
* `MixedGamma.base C` is the multiset of tempered blocks of $\psi_0'$: the blocks of $\varphi_0$ minus `JacquetBlocks.removedA ρ d t m` ($m-1$ copies of $(\rho_1,d)$ and one $(\rho_1,t)$), plus $m-2$ copies of $(\rho_1,d-2)$. At $d=2$ the added blocks have length zero and `initialStrings` gives them no entries.
* `MixedGamma.extendC C Δ` is the ordinary parameter change of case (c). To the ordinary blocks $\Delta$ of $\varphi_{\pi_0'}$ it adds, on the line $\rho_1$,
  * $m-2$ pairs of singles at doubled centers $\pm(d-1)$ and
  * one pair of Deligne length $k+1$ at doubled centers $\pm(d-1+k)$,

  each pair written with `JacquetGamma.twists`. It has one pair of singles fewer than `JacquetGamma.extendA C Δ` of case (a). These are the two factors `pair P (d-1) 1 ^ (m-2)` and `pair P (d-1+k) (k+1)` of the field `ordinary` of `MixedGamma.Expansion`.

## The presentations

A term `M : MixedGamma.Models X C D'` consists of:

* `Δ` and `source : JacquetGamma.Family X.D.factors X.φ₀ (extendC C Δ)`: presentations of the GL block, of $\psi_0$ and of $\varphi_{\pi_0}$ in the Weil bases `source.ρ`, with ordinary blocks `extendC C Δ`;
* `line : JacquetGamma.Line source X.block C.ρ`: the assumptions of the Weil spectrum computation on the line $\rho_1$, as in case (a);
* `n'`, `ψ₀'`, `φπ₀'` and `factors`: the factors of $D'$ are those of $X$ with only the rank, $\psi_0$ and $\varphi_{\pi_0}$ replaced, so the field, the GL block, the additive character and the measure are shared;
* `infinitesimal`: the infinitesimal parameters of $\psi_0'$ and $\varphi_{\pi_0'}$ are conjugate (`JacquetGamma.Infinitesimal`);
* `arthur`: the associated L-parameter of $\psi_0'$ is presented on `initialStrings (base C) + mixedStrings ρ (d-1)`, in the bases `source.ρ`;
* `standard`: $\varphi_{\pi_0'}$ is presented on $\Delta$, in the same bases;
* `k` and `A`: the mixed block on the hatted side, $\rho_1\boxtimes S_{d-1}\boxtimes S_2$, with `diagonal` presenting the associated L-parameter of `diagonalA A` on `initialStrings {(ρ,d), (ρ,d-2)}` (that is, $\rho_1\boxtimes S_1\boxtimes(S_d\oplus S_{d-2})$, since $S_{d-1}\otimes S_2=S_d\oplus S_{d-2}$), and `swap` presenting that of `swapRep A` on `mixedStrings ρ (d-1)`.

The statement does not construct the parameters or their presentations. It does not establish any embedding of representations either. It only turns given presentations into the gamma factor identities of `MixedGamma.Expansion`.

## Source

The parameter changes are those of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.6, pp. 132–137 (the auxiliary parameter $\psi_0'$, its member $\pi_0'$ and Lemma 7.6.2), with the ordinary block change of Corollary C.5.2, pp. 177–178. The tensor presentations and the separation of the epsilon values follow the formulas for `JacquetGamma.Family` and `JacquetGamma.scale` used in case (a) by `JacquetExpansionStatement`.
