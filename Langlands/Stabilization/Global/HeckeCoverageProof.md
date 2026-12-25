# Proof of simultaneous transfer on the twisted Hecke space

`heckeCoverage` proves [HeckeCoverageStatement](HeckeCoverage.md): under its
hypotheses, `P.Transfers` and `P.Covers H N d I` hold. The statement supplies
the `Covers` hypothesis of `HeckeTwistedStatement` for Arthur, *The
endoscopic classification of representations*, §3.2, (3.2.3), pp. 134–137,
with the transfer of Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.5.7 (1), p. 1215, used as in X.8.1 (2), p. 1241.
The implemented proof is a formal deduction from the hypotheses of the
statement and does not follow a printed argument.

Of the hypotheses, the proof uses `HeckeTestChartStatement` (passed
`HeckeLevelsStatement` and `AdelicUnitTestStatement`), the first conjunct of
`HeckeWhittakerStatement` (passed `Twisted.ProductStatement` and the Artin
product `HasArtinProduct ε`), the third conjunct of
`HeckeNormalizationStatement`, the first two clauses of
`AdelicTransferTraceStatement`, the charts `P.OrbitalCharts`, the test chart
`X.TestChart T K`, the fields `induction` and `bad` of each `(B.Inputs N).each j`,
and `H.Cofinal S N d I`.

## Transfer at a matching level

Fix a datum `j`, an ambient test `f`, an adelic representative `φ` with
`φ.val = f.val`, a level `V` and a source test `g` with
`(B.source j).tests.IsMatch V φ g`. Write `M` for `(B.source j).tests` and
`Y` for the stage `D.X (P.site j)`.

- The chart hypothesis at `j` gives Whittaker data `a` such that
  `P.OrbitalCharts j (a.epsilon ε)` holds. This consists of
  `HeckeNormalization.Contains (a.epsilon ε) M.bad`, a linear map `L` from the
  target orbital quotient to functions on the regular classes, the ambient
  identity `(P.M j).orbital f = L (h.inputs.onTests (M.ordinary φ))` for every
  `h : Valid (a.epsilon ε) M`, and for `g` a Hecke test `y` aligned with
  `sourceTest B j g` with `Y.stable y = L (M.target.classOf _ (M.stable g))`.
- The first conjunct of `HeckeWhittakerStatement` for `a` and `ε` gives
  `HasFiniteProduct (a.epsilon ε) 1`. The third conjunct of
  `HeckeNormalizationStatement` for this rescaling, applied to `M` and the
  containment above, gives some `h : Valid (a.epsilon ε) M`. The other parts of
  that conjunct are not used.
- `HeckeNormalization.class_of_match h` applied to the match gives
  `M.target.classOf _ (M.stable g) = h.inputs.onTests (M.ordinary φ)`.
  Applying `L` and combining with the two identities of the chart gives
  `(P.M j).orbital f = Y.stable y`, which is `(P.M j).Matches f y` by
  definition. Together with the alignment of `y` this is `P.Transfers`.

## One level for all active data

Fix an ambient test `f`.

- `HeckeTestChartStatement` applied to the test chart gives an equivalence
  `e` from `X.D.space` to `T.Test` with `(e f).val = f.val`, and eventually in
  `V` along `atTop` the conditions `X.V ⊆ V`, `f.val ∈ X.Level V` and
  `IsUnitOff K.L V (e f).val`. The proof adds the eventual condition
  `ram ⊆ V` (`eventually_ge_atTop`).
- `H.Cofinal` for `f` and `e f` holds frequently along `atTop`.
  `Filter.Frequently.and_eventually` and `Filter.Frequently.exists` give one
  level `V` where the cofinal clause and all the eventual conditions hold.
  Let `a` be `f.val` as a test at level `V`; then `includeLevel a = f` holds by
  definition, and the cofinal clause gives `H.AtTest I V a d S N (e f)`.
- For each datum `j` the proof chooses a source test `g j` and a Hecke test
  `y j`. Apply `AdelicTransferTraceStatement` to `(B.source j).tests`, the
  source norms and the stable coefficients `(B.source j).stable`, with the
  field `induction` of `(B.Inputs N).each j`.
  - If `j ∈ B.E V`, then `B.level` (with `ram ⊆ V`) gives `B.r j ⊆ V`. The
    field `bad` bounds the transfer bad set by `ram ∪ B.r j`, the ramification
    set of `S.atRam (B.r j)`, so it lies in `V`. The fixed-level clause gives
    `g j` with `IsMatch V (e f) (g j)`, and the transfer part above gives
    `y j` with `(P.M j).Matches f (y j)` and the alignment with
    `sourceTest B j (g j)`.
  - If `j ∉ B.E V`, nothing is required of the choice: `g j` is any test given
    by the eventual-match clause, and `y j` is zero.
- The active set of `P.system` at `V` is `B.E V` by definition, so these
  choices give `Matching B V (e f) g`, the matching `P.system.Matching V a y`
  (after rewriting `includeLevel a = f`) and the alignments at every active
  datum. This is `P.Covers H N d I`.

The level `V` depends on the test `f`, and so does the active set `B.E V`;
no finite set of data is fixed in advance.
