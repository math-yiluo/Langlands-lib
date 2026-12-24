# The ambient comparison of case (c) with its factor inputs from row pairs

The module `Langlands.Endoscopy.CoTempered.MixedBranchRows` gathers the hypotheses of
`MixedAmbientComparisonStatement` (module `MixedComparisonPair`) into one structure,
`AmbientInputs`. In this structure the change of the positive key at every endoscopic label
and the factor inputs of `MixedBranch.Factors` come from one family of row pairs
(`MixedKeyRows.RowPair`). From the inputs the module chooses one comparison of the two
ambient parameters. All declarations are proved from the four statements collected in
`Lemmas`. The module states no open statement.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (cited as AGIKMS), §7.6,
the final inductive step (case (c)) of the proof of (⋆). There Lemma 4.4.4 is applied to
the pair of ambient parameters with the Aubert duality of the common group. The comparison
at the positive keys uses one twisted endoscopic transfer for `GL_N(E) ⋊ θ`. The signs in
the formulas for the factors of the hatted families are the signs of the same transfer.
This module records that situation: the key change at each label and the factor inputs at
the labels `0` and `s₁` are built from the row pair at that label, and so carry its sign.

## Contents

Throughout, `J : PacketTable.Transfers B` is a family of transfers for a packet table `B`,
`c` is a star case of the packet range with chain `C`, `x y` are keys with a presentation
`p` of `x`, and `E : MixedGamma.Expansion c.X C X` is an expansion. The field data of the
case are `F` and `E.field` (`c.X.D.factors`), and `s₁` is the label
`move.symm (p.component p.flipAll)` of `y`.

- `Lemmas` is the conjunction of `MixedAmbientComparisonStatement`,
  `MixedComparisonAssemblyStatement`, `MixedBranchFactorsStatement` and
  `TransportMatchingStatement`. These are the premises and the conclusion of the
  implication `MixedAmbientComparisonStatement`.

- `AmbientInputs E` holds the hypotheses of `MixedAmbientComparisonStatement` for the pair
  `(y, x)` except the signs `β`, the field data `H`, the key changes `Kc` and the two
  families of factor inputs. In their place it has:
  - the row pairs: a size `size s`, degrees `dims s`, a family `family s` of A-parameters
    of the Weil group of `E`, and a row pair `rows s` from the positive key of `y` at `s`
    to the positive key of `x` at `move s`, for every `s`;
  - `keys s : KeyChange J (fieldData F E) _ _ (rows s).β`: the change of the positive key
    with the sign of the row pair, and `beta_sq`: `(rows s).β ^ 2 = 1`;
  - `nonvanishing` and `nonvanishing'`: the nonvanishing of the twisted characters
    (`MixedFactorSign.Nonvanishing`) at the positive keys of `x` at `move 0` and at
    `move s₁`;
  - `whole`: for every hatted family `Y` (`MixedMarkedSplit.Hatted`),
    `SameTrace (family 0) Y.X`;
  - `plus`: for every hatted family `Y`,
    `SameTrace (family s₁) (fun i => Y.X i.castSucc)`, the hatted family without its last
    member.

  The other fields are the hypotheses of `MixedAmbientComparisonStatement` under the same
  names: the infinitesimal data `R₀` and the negative factors `neg s : J.Negative R₀ Jd y x
  s (move s)`; the common Aubert duality `Jd` with `onto`, `sign_sq`, `pos_sign_sq` and the
  virtual-character identities `virtual_pos`, `virtual_neg`, `virtual`; the equality `hG`
  of the groups, the identification `move` of the labels with `det`, `hp` and the
  even-orthogonal clause `evenO`; the Galois involution `σ` of `E` over `F` with `hσ`,
  `continuous` and `split`, the `σ`-invariant additive character `ψW` and the full
  correspondence `cor`, `full`; the endoscopic hypotheses `ecr1`, `ecr1'`, `principal`,
  `matching`, `decompose`, `transport`, `endoscopic` and `ecr2`; and the data of the
  negative side `block`, `minus`, `classes`, `classes_dual`, `classes_block`, `parity`,
  `oldParity` and `glParity`.

- `AmbientInputs.exists_comparison I h`, for `h : Lemmas`: there is
  `T : MixedPairing.Comparison J y x` with `T.move = I.move`,
  `HEq (T.dual π) (I.Jd.dual _ π)` for every `π`, `HEq (T.neg s) (I.neg s).factor` for every
  `s`, and `Nonempty (MixedBranch.Factors E T)`. The proof applies
  `MixedAmbientComparisonStatement` with `β s := (I.rows s).β` and `Kc := I.keys`. The
  factor input for a hatted family `Y` at `0` is
  `MixedKeyRows.RowPair.factorInput` of `(I.rows 0).reindex (I.whole Y hY)`. The one for
  `Y` without its last member at `s₁` is the same with `I.plus`.

- `AmbientInputs.comparison I h` is the comparison chosen by `exists_comparison`.
  `comparison_move`, `comparison_dual` and `comparison_neg` give its identification,
  duality and negative factors, and `factors` gives `MixedBranch.Factors E
  (I.comparison h)`. A consumer that needs one comparison, for instance to state a further
  property of its identification, can refer to `I.comparison h`.

- `AmbientInputs.exists_factors_and I h Q hQ`: if a property `Q` of comparisons holds for
  every comparison `T` with `T.move = I.move` and `HEq (T.dual π) (I.Jd.dual _ π)` for every
  `π`, then some comparison has both the factor inputs and `Q`.

## Producers of the inputs

- `keys`: `MixedKeyRows.RowPair.keyChangeOfMatchingData` (module `MixedKeyCharts`) gives a
  key change with sign `(rows s).β` from orbit charts at the two positive keys and one
  normalized matching datum that gives the principal matching at both keys.
- `nonvanishing`, `nonvanishing'`: `MixedKeyNonvanishing.nonvanishing_pos` (module
  `MixedKeyNonvanishing`) at `s := 0` and at `s := s₁`, with the key changes `keys s`.
  It assumes `PacketNonvanishingStatement` and needs multiplicity one, an occurrence and
  the determinant action at the positive keys of `x`.
- `whole`: when `family 0` is the family `Y₀.X` of one hatted family `Y₀`,
  `HattedTraceStatement` (module `MixedKeyRows`) gives `SameTrace Y₀.X Y.X` for every
  hatted family `Y`.
- `plus`: when in addition `family s₁` is `fun i => Y₀.X i.castSucc`,
  `MixedKeyRows.SameTrace.castSucc` gives the trace identity without the last members,
  provided those agree.

## Lean notes

`AmbientInputs` has fourteen universe parameters. Applications fix `y` by name
(`AmbientInputs (y := y) …`), because `y` occurs only in the types of the fields and
cannot be inferred from `E`.
