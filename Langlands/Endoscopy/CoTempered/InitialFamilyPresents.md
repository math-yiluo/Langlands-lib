# Initial family shapes as block presentations

Module `Langlands.Endoscopy.CoTempered.InitialFamilyPresents`.

Source: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix C.5, Corollary C.5.2 (printed p. 178), as used in
§§7.4–7.6.

## The mathematics

Two ways of writing an L-parameter as a direct sum occur in the Library:

* `InitialFamilyShape F E χ ρ Δ` (module `CoTempered.InitialTensor`): `χ` is
  conjugate to the block-diagonal sum of the blocks `ρ b |·|^(c/2) ⊠ S_d`
  (`Parameter.blockEntry`, module `Parameter.BlockGamma`), one block for each label
  `(b, c, d)` of the multiset `Δ` of triples (class, doubled twist, Deligne length);
* `StandardParameter.Realizes φ M` (module `CoTempered.StandardParameter`): `φ` is
  conjugate to the direct sum of the L-parameters in the multiset `M`; this is the
  form of the L-parameter of a standard module used in AGIKMS Corollary C.5.2,
  whose block-sum form is proved in the module `CoTempered.StandardBlockSum`.

Both are instances of `Parameter.Presents` (module `Parameter.BlockConjugacy`):
simultaneous conjugacy to the block-diagonal sum over a multiset of labels of a
fixed family of blocks. This module identifies `InitialFamilyShape` with the
presentation by the family `shapeBlock`, and deduces how a shape and a realization
determine each other when the blocks of the shape are blockwise conjugate to the
pieces. The block sums of Corollary C.5.2 then follow from shapes of the added term
`Q`, and shapes of the larger parameter follow from shapes of the smaller one.

## Conventions

* Labels are triples `l = (b, c, d) : W × ℤ × ℕ+` with a positive Deligne length.
  `initialLabel l = (b, c, (d : ℕ))` is the triple used in the multisets of
  `InitialFamilyShape` (`initialLabel_injective`).
* `shapeBlock F E ρ l` is the block `blockEntry F E (ρ b) c d`, i.e.
  `ρ b |·|^(c/2) ⊠ S_d`, in the coordinates `Fin (m b) × Fin d`.
* `pieceValue x`, `paired c M` (the multiset `M` together with the conjugate duals
  of its pieces, the ordinary duals in the split case `c = none`) and `reflect c` are
  those of `CoTempered.StandardParameter` and `CoTempered.StandardBlockSum`. All
  conjugacies are simultaneous conjugacies of matrix families (`Parameter.SimConj`).

## Results

* `initialFamilyShape_iff_presents`: `InitialFamilyShape F E χ ρ (N.map initialLabel)`
  holds if and only if `χ` is presented by `N` in the family `shapeBlock F E ρ`.
* `InitialFamilyShape.exists_presents`: every shape `Δ` is `N.map initialLabel` for
  a presentation by some `N`.
* `realizes_paired_iff_presents`: if for each `s ∈ R` the piece `P s` is conjugate to
  the block `B (lab s)` and its conjugate dual to `B (dlab s)`, then
  `Realizes Q (paired c (R.map P))` holds if and only if `Q` is presented by
  `R.map lab + R.map dlab` in the family `B`.
* `realizes_paired_iff_initialFamilyShape`: the same with the presentation replaced
  by `InitialFamilyShape F E Q ρ ((R.map lab + R.map dlab).map initialLabel)`.
* `realizes_replicate_iff_initialFamilyShape`: for `k` copies of one piece `x`,
  conjugate to the block of `l`, with conjugate dual conjugate to the block of `l'`:
  `Realizes Q (paired c (replicate k x))` if and only if `Q` has the shape
  `replicate k (initialLabel l) + replicate k (initialLabel l')`.
* `isBlockSum_single_of_initialFamilyShape` (pattern of case (b)): under the
  hypotheses of `StandardParameter.isBlockSum_single` with the added term given by a
  shape `replicate (k 0) (initialLabel l) + replicate (k 0) (initialLabel l')`, where
  the piece of `seg 0` is conjugate to the block of `l` and its conjugate dual to the
  block of `l'`, `IsBlockSum φ φ' Q`. This is the case `y = x` of Corollary C.5.2,
  `φ ≅ φ' ⊕ (ρ(|·|^x ⊕ |·|^{-x}) ⊠ S_1)^{⊕ k_x}`, which is the form used in
  case (b) of AGIKMS §7.5.
* `isBlockSum_one_after_first_of_initialFamilyShape` (pattern of cases (a) and
  (c)): the same for `StandardParameter.isBlockSum_one_after_first`, with the added
  term given by the labels `lab` and `dlab` of the removed segments
  `replicate (k 0 - 1) (seg 0) + {seg s}` and of their conjugate duals.
* `initialFamilyShape_of_negativeString`: under the hypotheses of
  `StandardParameter.presents_of_negativeString`, if the smaller parameter `φ'` has
  the shape `Δ'`, then the larger parameter `φ` has the shape `Δ'` plus the labels
  `lab` and `dlab` of the removed segments `ECR.negativeSegments seg s k` and of
  their conjugate duals.

## Proofs

`initialFamilyShape_iff_presents` unfolds both definitions: the enumerations
`(b i, c i, d i)` of the shape and `v i` of the presentation correspond, the blocks
`blockFamily F E (fun i => ρ (b i)) c d` and `blockDiagonal' (shapeBlock ∘ v)` agree
by definition, and the multisets of labels agree because `initialLabel` is
injective (`Multiset.map_injective`). `realizes_paired_iff_presents` writes both
multisets as images of `R.map Sum.inl + R.map Sum.inr` (labels in `Δ ⊕ Δ`, the left
copy for the pieces and the right copy for their conjugate duals) and applies
`Parameter.Presents.map_of_mem` in each direction with the blockwise conjugacies.
The remaining results combine these with `isBlockSum_single`,
`isBlockSum_one_after_first` and `presents_of_negativeString` of the module
`CoTempered.StandardBlockSum`.
