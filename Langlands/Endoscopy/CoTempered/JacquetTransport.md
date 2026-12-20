# Block transport for ascending derivatives

`DerivativeSystem.cotValue` multiplies the tempered value on a block by the correction of Lemma 7.1.2. It is used only on the support of the tempered parameter. In §7.4, `ascend ρ d σ k` starts with the full derivative at length $d=2x+1$, and successively takes full derivatives at lengths $d+2,\ldots,d+2k$. The value `none` indicates a zero derivative at some step. `JacquetBlocks.shifted` reads the old generator value two lengths higher on the affected string, and the old value on the same block elsewhere. This includes the lower block when it was already present.

In §7.5, `DerivativeSystem.OddRule` is a hypothesis on a derivative operator `prev` of order $m-1$. It states the tempered conclusion of Theorem C.4.4(1) for a block of length at least two and odd multiplicity $m$ whose full derivative vanishes. The new parameter is `residualB` and the character agrees on the corresponding generators. This formulation presupposes a system of tempered representations with a derivative interpretation. It does not construct derivatives on a classical group.

`first_lowering` identifies the full change at the bottom with `residualA` for $t=d$. `next_counts` proves that after the change ending at $t$, that length is absent and length $t+2$ has the original multiplicity. Thus when the latter multiplicity is one, `next_lowering` fills the gap and gives `residualA` for the new endpoint $t+2$. The proof adds the removed multisets back on both sides and cancels them by the balance identities.

`correction_balance` and its two specializations compare the correction on the same generator before and after a change. Projection to the Weil labels preserves the multiset if $d>2$. If $d=2$, only the count of the affected Weil label can change, and the hypothesis for that label requires even generator length, where the correction is one.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See Lemma 7.1.2, Lemma 7.2.3 p. 125, §§7.4–7.5 pp. 129–132 and Theorems C.4.3–C.4.4 pp. 174–175. The count and correction identities are consequences of those block formulas.
