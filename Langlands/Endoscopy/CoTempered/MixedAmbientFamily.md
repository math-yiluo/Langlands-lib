# The ambient comparison inputs of case (c) from a hatted family

The module `Langlands.Endoscopy.CoTempered.MixedAmbientFamily` builds the families and row
pairs of the ambient comparison inputs `MixedBranchRows.AmbientInputs` at `0` and at `s₁`
from one hatted family. It states one open statement, `HattedAmbientStatement`. Every other
declaration is proved from results in the Library.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (cited as AGIKMS). In §7.6
case (c), in good type, the induction step applies Lemma 4.4.4 to the pair of ambient
parameters `(y, x)`. The factor inputs of that comparison are the signs `β` of
Proposition 4.5.2 and Corollary 4.5.3, at the label `0` for the hatted parameter and at
`s₁ = move.symm (p.component p.flipAll)` for the hatted parameter without its GL block.
Proposition 4.5.2 applies because the mixed block has the shape `φ₀ ⊠ S₂` and the other
blocks are tempered.

The decomposition into local inputs and row data, and the glued row data below, are
internal to the Library. They split the fields of `AmbientInputs` into those that involve
the families of the row pairs and those that do not.

## Families and row pairs

The section `Rows` works with any family `Y : MixedSplit.Family lift A₀ G` of A-parameters
of the Weil group of `E`, with a Galois involution `σ` (continuous, trivial exactly in the
split case), an invariant additive character `ψW` and a full correspondence `cor`.

- `pos_whole`, `pos_plus`: if all members have positive degree, then the family and the
  family without its last member have positive total degree. The second contains the
  mixed member `Y.k.castSucc`.
- `temp_plus`: the members of `Y` without its last member, other than the mixed one, are
  tempered.
- `arthurRows_whole`, `arthurRows_plus`: assume `ArthurRowStatement`. If all members have
  positive degree, then there are Arthur rows `MixedOperators.ArthurRow` of `Y.X`, of
  `Y.X` without its last member, and of the swaps of both. All members have the common
  parity `Y.ε`, and swapping keeps it (`MixedOperators.swap_parity`).
- `GLMatching σ hσ ψW cor D Z a`: every Arthur row of the family `Z` is the GL row of the
  key `a`, that is, there is a `MixedOperators.Row` from its representation and action to
  `D.gl a`.
- `exists_rowPair_whole`, `exists_rowPair_plus`: assume `ArthurRowStatement` and
  `MixedOrdinarySwapStatement`. Suppose that all members have positive degree, that the
  mixed member has the shape `MixedOperators.Shape`, that the total degree is the degree of
  the key `b`, and that the family has the GL matching at `a` and its swap at `b`. Then
  there is a row pair `MixedKeyRows.RowPair` of the family from `a` to `b`, for `Y.X` and
  for `Y.X` without its last member. Its sign is the terminal sign `ordinaryBeta` of
  `MixedOrdinarySwapStatement` (`RowPair.ofOrdinary`).

## The hatted family

In the section `Hatted`, `E : MixedGamma.Expansion c.X C X` is an expansion, and "hatted"
means `MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg`.

- `exists_hatted`: assume `MixedHattedStatement` and case (c) (`C.CaseC`). Let `ε` be a
  common parity of the blocks of `c.blocks` and of the GL block. Let `τ` be Weil models of
  the labels, trivial on `SL₂`, with `τ C.ρ` having the single constituent
  `c.blocks.basis C.ρ`, and suppose `E.A` is conjugate to `τ C.ρ ⊠ S_(d-1) ⊠ S₂`. Then a
  hatted family of `E.A` exists. This is the last conclusion of `MixedHattedStatement`.
- `shape_of_heq`: a member equal (`HEq`) to a parameter of shape `φ₀ ⊠ S₂` has that shape.
- `shape`: assume `MixedBlockShapeStatement`. Under the same hypotheses on `τ` and `E.A`,
  the mixed member `Y.X Y.k.castSucc` of every family `Y` of `E.A` has the shape
  `MixedOperators.Shape` (AGIKMS Proposition 4.5.2). The mixed member is `E.A` (fields
  `mixedDim` and `mixed` of `MixedSplit.Family`).

## Local inputs and row data

In the section `Inputs`, `x y` are keys of a packet table with transfers `J`, `p` is a
presentation of `x`, and `c` is a case.

- `LocalInputs`: the fields of `AmbientInputs` for the pair `(y, x)` that do not involve the
  families of the row pairs. These are the infinitesimal data `R₀`, the duality `Jd`, the
  identification `move` of the endoscopic labels, the Weil-group data `σ`, `ψW`, `cor`,
  ECR1 at the positive keys, the co-tempered negative factors `neg`, the test-function
  decomposition and transport, ECR2, the block `block` of the negative side at
  `p.component p.flipAll` with its classes, the common parity `parity`, and the
  nonvanishing at the target positive keys at `0` and at `s₁`. Each field has the type of
  the field of `AmbientInputs` with the same name.
- `LocalInputs.RowsAt L s`: the row data at a label `s` of `y`. They consist of a family of
  A-parameters of the Weil group of `E`, a row pair of it from the positive key of `y` at
  `s` to that of `x` at `move s`, a key change `KeyChange` with the sign `β` of the row
  pair, `β ^ 2 = 1`, and the principal Aubert identity `PrincipalAubert` at the positive
  key of `y` for the twist of that key change.
- `LocalInputs.s₁`: the label `L.move.symm (p.component p.flipAll)`.
- `LocalInputs.toAmbient`: `AmbientInputs` at `E` from local inputs, row data at every
  label, and the total characters `whole` and `plus` of the families at `0` and at `s₁`.
  The identification and the duality are those of `L` (`toAmbient_move`, `toAmbient_Jd`).
- `LocalInputs.glue r₀ r₁ other`: row data at every label, equal to `r₀` at `0`, to `r₁` at
  `s₁`, and to `other s` at the other labels.
- `LocalInputs.component_ne_zero`: `p.component p.flipAll ≠ 0`. The negative side at that
  component is `{L.block}`, and the negative side `ECR.Parameter.minus` at `0` is empty.
- `glue_zero`, `glue_s₁`: the glued row data at `0` is `r₀`, and at `s₁` it is `r₁`. For
  the second, `s₁ ≠ 0` follows from `component_ne_zero`.
- `LocalInputs.KeyData L s P`: key data at `s` for a row pair `P` of a family. These are a
  key change with the sign `P.β`, `P.β ^ 2 = 1`, and the principal Aubert identity for that
  key change.
- `LocalInputs.exists_rowsAt`: from a row pair of a family `Z` at `s` and key data for every
  row pair of `Z`, there is row data at `s` whose family is `Z` (`HEq`). Its family has the
  total character of every family with the total character of `Z`.

## The open statement

`HattedAmbientStatement` assumes `HattedTraceStatement`, `MixedBlockShapeStatement`,
`ArthurRowStatement` and `MixedOrdinarySwapStatement`. Let `L` be local inputs, `E` an
expansion, `τ` Weil models of the labels as in `shape`, and `Y₀` a hatted family of `E.A`.
Suppose:

- the total degree of `Y₀` is the degree of the target positive key
  `(J.choice x (L.move 0)).pos.key`, and the total degree of `Y₀` without its last member is
  that of `(J.choice x (L.move L.s₁)).pos.key`;
- `Y₀.X` has the GL matching at the source positive key `(J.choice y 0).pos.key` and its
  swap at the target positive key at `0`; the same holds for `Y₀.X` without its last member
  at `L.s₁`;
- every row pair of `Y₀.X` at `0`, and every row pair of `Y₀.X` without its last member at
  `L.s₁`, has key data;
- there are row data at every label other than `0` and `L.s₁`.

Then there are inputs `I : MixedBranchRows.AmbientInputs` at `E` with `I.move = L.move` and
`I.Jd = L.Jd`, whose family at `0` is `Y₀.X` and whose family at `L.s₁` is `Y₀.X` without
its last member (both as `HEq`).

The statement does not assert the hypotheses. The degrees, the GL matchings, the key data
and the row data at the other labels remain inputs. At a label where the mixed block lies
on the negative side, the positive family can be entirely tempered. Then
`RowPair.ofOrdinary` does not apply, which is why the row data at the other labels are
taken as given. No result in the Library gives `β ^ 2 = 1` for the sign `ordinaryBeta`;
the Library gives only `ordinaryBeta_ne_zero`.

The intended proof glues the row data from `exists_rowsAt` at `0` and `s₁`. The row pairs
come from `exists_rowPair_whole` and `exists_rowPair_plus`, with the shape from `shape` and
positive degrees from the hatted family. `whole` and `plus` follow from
`MixedComponentScalarInputs.sameTrace_hatted` and `sameTrace_hatted_castSucc`.
