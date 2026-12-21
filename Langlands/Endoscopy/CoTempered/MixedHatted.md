# The hatted auxiliary family at the same type

`MixedHattedStatement` covers the parameters of case (c) of Lemma 7.2.3 that enter the same-type branch of Lemma 7.6.2. From the good-parity realization of the original blocks, Weil models and a tensor model of the mixed block, it provides:

* the three presentations `diagonal`, `swap` and `arthur` of `MixedGamma.Models` (module `MixedExpansion`), which concern the mixed block and the smaller A-parameter $\psi_0'$;
* the hatted Arthur family `MixedSplit.Family` (module `MixedSplit`) of $\widehat\psi'$, with its weight string decomposition `MixedRank.Diagonal` (module `MixedRank`).

The file states this implication and does not prove it.

## Setting

Let $C$ be the chosen chain of the case data $X$, with Weil label $\rho_1$ (`C.ρ`), endpoints $d$ (`C.d`) and $t$ (`C.t`), and assume `C.CaseC`. In the notation of the source, $d=2x+1$ and $t=2y+1$, and

$$\phi_{\sigma_0'} = \phi_0 - \rho_1\boxtimes(S_d^{\oplus m-1}\oplus S_t) \oplus \rho_1\boxtimes S_{d-2}^{\oplus m-2},\qquad \widehat\psi_0' = \phi_{\sigma_0'}\oplus\rho_1\boxtimes S_{d-1}\boxtimes S_2 .$$

The hatted smaller parameter of Lemma 7.6.2 is $\widehat\psi' = \phi_{\mathrm{GL}}\oplus\widehat\psi_0'\oplus{}^c\phi_{\mathrm{GL}}^\vee$. In the Library it is `(MixedShift.replacement X C dual hρ hg).ambient`, a multiset of triples (Weil label, Deligne dimension, Arthur dimension). It consists of the GL block, the positive-length blocks of $\phi_{\sigma_0'}$ with Arthur dimension one, the mixed block $(\rho_1,d-1,2)$, and the conjugate-dual GL block. Here `dual` is the conjugate-dual involution on Weil labels. It is required to fix $\rho_1$ and the label `X.block` of the GL block.

## Hypotheses

* `R : StarCaseRealization X T` realizes the blocks of the original tempered parameter $\phi_0$ by Weil–Arthur blocks `R.block j`. Their Weil classes are given by the embedding `R.basis` of the labels into irreducible Weil classes.
* One sign $\varepsilon$ is a parity of every block `(R.block j).A` and of the GL block `X.D.factors.gl`, for the conjugation action `X.D.factors.action`. This is the hypothesis of the same-type branch: $\psi_{\mathrm{GL}}$ has the type of $\psi_0$.
* `ρ b` is a Weil model for each label `b`: an L-representation trivial on $\mathrm{SL}_2$. The Weil part of `ρ C.ρ` has `R.basis C.ρ` as its only constituent.
* `A` is the hatted mixed block $\rho_1\boxtimes S_{d-1}\boxtimes S_2$: it is conjugate to `arthurBlock (ρ C.ρ) (d-1) 2`.

## Conclusions

1. The associated L-parameter of `diagonalA A` is presented on `initialStrings {(ρ₁,d), (ρ₁,d-2)}` in the bases `ρ`. This is $\rho_1\boxtimes S_1\boxtimes(S_d\oplus S_{d-2})$, since $S_{d-1}\otimes S_2=S_d\oplus S_{d-2}$.
2. The associated L-parameter of `swapRep A`, that is of $\rho_1\boxtimes S_2\boxtimes S_{d-1}$, is presented on `MixedGamma.mixedStrings ρ₁ (d-1)` in the bases `ρ`.
3. Let `ψ` be an A-representation conjugate to a block-diagonal sum of blocks `arthurBlock (ρ (b i)) (a i) (c i)`, after a reindexing `e`. Suppose its triples $(b_i,a_i,c_i)$ are the positive-length blocks $(b,1,l)$ of `MixedGamma.base C` together with $(\rho_1,2,d-1)$. Then the associated L-parameter of `ψ` is presented on `initialStrings (base C) + mixedStrings ρ₁ (d-1)` in the bases `ρ`. The length filter drops the length-zero blocks that `base C` contains when $d=2$.
4. For every `dual` as in the setting there are a family `Y : MixedSplit.Family lift A (swapRep gl)` and an enumeration `z` of its blocks by triples, such that:
   * `MixedRank.Diagonal lift Y.X` exists for the blocks `(replacement X C dual hρ hg).blocks`;
   * the multiset of the `z j` is $\widehat\psi'$;
   * every member `Y.X j` has positive dimension;
   * each `Y.X j` is conjugate to `arthurBlock τ a c` with $(a,c)$ the dimensions recorded in `z j`. Here `τ` is a Weil model, trivial on $\mathrm{SL}_2$, whose Weil part has `R.basis` of the label of `z j` as its only constituent.

   The family carries `A` at its mixed index and the swapped GL block `swapRep gl` at its last index, as `MixedSplit.Family` requires.

The first three conclusions are the fields `diagonal`, `swap` and `arthur` of `MixedGamma.Models`, with the Weil models `ρ` as the bases `source.ρ`. The fourth supplies the family and the diagonal decomposition that `MixedSplitStatement` and `MixedRankStatement` take as data. What remains assumed is a realization of the original blocks, Weil models and the tensor model of the mixed block.

## Mathematical content

Mathematically, the members of the family realizing $\widehat\psi'$ are: the swapped GL block; the swapped blocks `swapRep (R.block i).A` of $\phi_0$ that $\phi_{\sigma_0'}$ keeps; when $d>2$, $m-2$ blocks of length $d-2$ on $\rho_1$; the mixed block `A`; and the swapped GL block again for the conjugate dual, which has the same label because `dual` fixes `X.block`. Swapping preserves parity, so all of them have parity $\varepsilon$. The mixed block has the parity of $\rho_1\boxtimes S_d$ because $(d-1)+2-1\equiv d-1\pmod 2$. Its diagonal restriction is $\rho_1\boxtimes(S_d\oplus S_{d-2})$, which gives the weight strings of `MixedRank.Diagonal` for the tempered diagonal parameter `M.extend M.diagonal` of `MixedInduction`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.6, pp. 132–137: the parameters $\phi_{\sigma_0'}$, $\widehat\psi_0'$ and $\psi'$ before Lemma 7.6.2, and the proof of Lemma 7.6.2 (pp. 135–137). The proof applies Corollary 4.5.3 to $\widehat\psi'$, with $\widehat\psi'_+=\phi_{\mathrm{GL}}\oplus\phi_{\sigma_0'}\oplus\rho_1\boxtimes S_{d-1}\boxtimes S_2$ and $\widehat\psi'_-=\phi_{\mathrm{GL}}$, when $\psi_{\mathrm{GL}}=\widehat\phi_{\mathrm{GL}}$ has the same type as $\psi_0$. The tensor coordinates follow those of `MixedGamma.Models`.
