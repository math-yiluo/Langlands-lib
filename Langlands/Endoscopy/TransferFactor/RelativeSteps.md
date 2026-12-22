# The steps of the proof of Langlands–Shelstad Theorem 3.7.A (statements)

Module `Langlands.Endoscopy.TransferFactor.RelativeSteps`.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*,
Math. Ann. 278 (1987), Theorem 3.7.A and its proof (PDF p. 28), the remark after it
(p. 29: "the same lemmas show that the factor $\Delta_0(\gamma_H,\gamma_G)$ is independent
of these choices"), and the lemmas that proof uses: 3.2.B (p. 22), 3.2.C and 3.2.D
(p. 23), 3.3.B and 3.3.C (p. 24), 3.3.D (p. 25), 3.4.A (p. 26), 3.5.A with the remark
before it (p. 27), §3.6 (p. 28), and (2.6.1), (2.6.2) (p. 19).

The module proves nothing. It states the steps of LS's proof of Theorem 3.7.A for the factor
`deltaZero` of a quasi-split group (from `Langlands.Endoscopy.TransferFactor.Relative`),
and the implication from the steps to `DeltaZeroIndependenceStatement` (from
`Langlands.Endoscopy.TransferFactor.RelativeStatements`).

## How the choices are split

A value of `QuasiSplitChoice F K L G H` has three groups of fields:

- the *embedding data*: the tori `torus` ($T$) and `torusH` ($T_H$) with their inclusions,
  the admissible embedding `embedding` ($T_H\to T$) and the point `point`
  ($\delta_H\in T_H(F)$ with image $\gamma_H$);
- the `a`-data `aData` and the χ-data, in the two forms `chi` (characters of
  $F_\alpha^\times$) and `weilChi` (characters of $W_{+\alpha}$);
- the *splitting data*: `sT` ($s_T\in\hat T$), the root data `rootDatum`, `rootDatumH` with
  the bases `base`, `baseH` (the Borel subgroups $B\supseteq T$, $B_H\supseteq T_H$ over
  $K$), the embedding `dualTorus` of $\hat T$ in $\hat G$, and the root homomorphisms
  `rootHom`, `rootHomH` of the Γ-splittings of ${}^LG$ and $\mathcal H$ used for
  $\Delta_{III_2}$.

The structure-update notation `{ c with aData := a }` keeps all fields of `c` except the
ones named.

## Statements

All five statements quantify over the same data as `DeltaZeroIndependenceStatement` and
assume `IsQuasiSplitTransferData`. The first four also take points $\gamma_H$, $\gamma_G$
and assume that $\gamma_G$ is strongly regular (`IsStronglyRegularPoint`).

- `DeltaZeroTransportStatement`. Let `c` and `c'` be admissible choices for
  $(\gamma_H,\gamma_G)$ (`IsQuasiSplitChoice`). Then there are `a`-data, χ-data and
  splitting data for the embedding data of `c'` such that `c'` with these fields is
  admissible for $(\gamma_H,\gamma_G)$ and has the same `deltaZero` as `c`.
  In LS, two admissible embeddings for the same $\gamma_H$ are $A(T)$-conjugate, and the
  remaining choices are transported along the conjugation. Under this transport
  $\Delta_I$ is multiplied by $\langle g_T,s_T\rangle^{-1}$ (Lemma 3.2.B) and
  $\Delta_{III_1}$ by $\langle g_T,s_T\rangle$ (Lemma 3.4.A, for quasi-split $G$).
  $\Delta_{II}$ does not change (Lemma 3.3.B), nor does $\Delta_{III_2}$ (the remark
  before Lemma 3.5.A). $\Delta_{IV}$ depends only on $(\gamma_H,\gamma_G)$ (§3.6).
- `DeltaZeroSplittingChangeStatement`. Suppose `c` is admissible and so is `c` with its
  splitting data replaced. Then the two choices have the same `deltaZero`. In LS, $s_T$ is
  the image of $s$ under the map $\hat T\to\hat G$ attached to the embedding (§3.1). The
  conjugacy class of the χ-data embedding ${}^LT\to{}^LG$, and with it $\Delta_{III_2}$,
  does not depend on the Γ-splitting (2.6.1) or on the Borel subgroup $B$ (2.6.2).
- `DeltaZeroADataChangeStatement`. Suppose `c` is admissible and so is `c` with its
  `a`-data replaced. Then the two choices have the same `deltaZero`. Write
  $a'_\alpha=a_\alpha b_\alpha$. Then $\Delta_I$ is multiplied by
  $\prod\chi_\alpha(b_\alpha)$ and $\Delta_{II}$ by $\prod\chi_\alpha(b_\alpha)^{-1}$,
  both products over representatives of the symmetric orbits outside $H$
  (Lemmas 3.2.C, 3.2.D and 3.3.C).
- `DeltaZeroChiDataChangeStatement`. Suppose `c` is admissible and so is `c` with its
  χ-data (both `chi` and `weilChi`) replaced. Then the two choices have the same
  `deltaZero`. Write $\chi'_\alpha=\chi_\alpha\zeta_\alpha$. Then $\Delta_{II}$ is
  multiplied by $\prod_{\rm asymm}\zeta_\alpha(\gamma_\alpha)
  \prod_{\rm symm}\zeta_\alpha(\delta_\alpha)$ (Lemma 3.3.D), and $\Delta_{III_2}$ by the
  inverse of the same product (Lemma 3.5.A). The products are over representatives of the
  pairs $\pm O$ of asymmetric orbits outside $H$ and of the symmetric orbits outside $H$.
- `DeltaZeroIndependenceReductionStatement`. The four statements above together imply
  `DeltaZeroIndependenceStatement`.

## Relation to `DeltaZeroIndependenceStatement`

Each of the four step statements is a special case of `DeltaZeroIndependenceStatement`.
For the three change statements, take the second choice to be the modified choice. For
`DeltaZeroTransportStatement`, take the fields of `c'` itself. So
`DeltaZeroIndependenceStatement` implies each step, and
`DeltaZeroIndependenceReductionStatement` states the converse.

The three change statements require both choices to be admissible. Admissibility of the
modified choice is not automatic. For example, the condition `IsWeilChiDatum` on new χ-data
in the form `weilChi` does not follow from `IsChiDatum` and the compatibility with `chi`
through the input `art`, which is arbitrary here.
