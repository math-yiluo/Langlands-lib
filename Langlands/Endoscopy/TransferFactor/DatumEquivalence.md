# The transfer factor of an equivalent endoscopic datum (statement)

Module `Langlands.Endoscopy.TransferFactor.DatumEquivalence`.

For the Weil-domain statement, see [WeilDatumEquivalence](WeilDatumEquivalence.md).
The proposition here uses the unsatisfiable fixed-data predicate of `RelativeStatements`;
see the scope discussion in [WeilRelativeStatements](WeilRelativeStatements.md).

This module states, for a quasi-split group $G$ over a nonarchimedean local field $F$, that the
factor $\Delta_0=\Delta_I\Delta_{II}\Delta_{III_1}\Delta_{III_2}\Delta_{IV}$ of
`Langlands.Endoscopy.TransferFactor.Relative` (`deltaZero`) is the same for two equivalent
endoscopic data.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), the remark at the end of §4.4 (p. 34): "it is only the equivalence class of
$(H,\mathcal H,s,\xi)$ that matters for the definition of $\Delta$." Equivalence of endoscopic data
is LS (1.2). In the Library it is `EndoscopicDatum.IsEquivalence` (from
`Langlands.Endoscopy.Data.Basic`, following Kottwitz–Shelstad, *Foundations of twisted
endoscopy*, (2.1.5)–(2.1.6)): an element $x\in\hat G$ with $x\mathcal H x^{-1}=\mathcal H'$ and
$xsx^{-1}\in Z(\hat G)\,s'$. The automorphism group $\mathrm{Aut}(D)$ is `EndoscopicDatum.aut`,
the set of $x$ with `IsEquivalence D D x`.

The module proves nothing.

## Definitions

- `conjSection x s` is the function $w\mapsto x\,s(w)\,x^{-1}$. Applied to the section `s₀` of
  ${}^LG$ or to the section `sH` of $\mathcal H$, it is the section carried by conjugation by $x$.
- `conjEmbedding x j` is the homomorphism $t\mapsto x\,j(t)\,x^{-1}$. Applied to the embedding
  `jH` of the dual torus of the splitting `dH` of $H$, it is the embedding carried by
  conjugation by $x$.

## Statement

`DeltaZeroEquivalenceStatement` quantifies over the same data as the statements of
`Langlands.Endoscopy.TransferFactor.RelativeStatements` (with `IsQuasiSplitTransferData` for the
fixed data of `D`), a second endoscopic datum `D'` for the same L-group, and an element $x$ with
`D.IsEquivalence D' x`. Fix a strongly regular $\gamma_G$ and a point $\gamma_H$ of $H$. Let `c` be
admissible choices for $(\gamma_H,\gamma_G)$ and the datum `D` with the fixed data `jH`, `s₀`,
`sH` (`IsQuasiSplitChoice`). Let `c'` be admissible choices for $(\gamma_H,\gamma_G)$ and `D'` with
the conjugated fixed data `conjEmbedding x jH`, `conjSection x s₀`, `conjSection x sH`. Then
`deltaZero` for `D` at `c` equals `deltaZero` for `D'` at `c'`.

Since $\Delta(\gamma_H,\gamma_G;\bar\gamma_H,\bar\gamma_G)=\Delta_0(\gamma_H,\gamma_G)/
\Delta_0(\bar\gamma_H,\bar\gamma_G)$ for quasi-split $G$ (LS 3.7), the same equality holds for
relative factors.

The case $D'=D$ is the action of $\mathrm{Aut}(D)$: for $x\in\mathrm{Aut}(D)$, the factor for the
fixed data `jH`, `s₀`, `sH` equals the factor for the conjugated data.

## Scope

- The group $H$, its $F$-splitting `dH`, the splitting `dG` of $G$ and the map `ℓ` of
  cocharacter lattices are the same for `D` and `D'`. On the dual side, the identifications
  `jH`, `s₀` and `sH` are carried along by $x$. The automorphism of $H$ that an element of
  $\mathrm{Aut}(D)$ induces is not formalized, and so neither is the resulting statement
  $\Delta(\alpha(\gamma_H),\gamma_G)=\Delta(\gamma_H,\gamma_G)$ with $\gamma_H$ moved by that
  automorphism.
- In LS the L-group ${}^LG$ with its section $w\mapsto 1\rtimes w$ is fixed, and only the datum
  is replaced. Here the section `s₀` is conjugated by $x$ as well. A comparison that keeps `s₀`
  fixed is not stated.
- The statement does not assume `IsQuasiSplitTransferData` for `D'` with the conjugated data.
  Conjugation by $x$ preserves ${}^LG$ and carries $\mathcal H$ onto $\mathcal H'$. It carries
  each condition on `jH`, `s₀`, `sH` (`IsLGroupSplitting`, `IsCompatibleDualTori`) for `D` to the
  same condition for the conjugated data and `D'`, and the other conditions do not involve the
  dual side.
- As in `RelativeStatements`, only quasi-split $G$ is covered, and the statement does not assert
  that admissible choices exist.
