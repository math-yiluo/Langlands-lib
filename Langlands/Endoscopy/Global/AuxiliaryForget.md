# Quasi-split auxiliary data as auxiliary data

Arthur, *A stable trace formula I*, §4, p. 58, attaches to an endoscopic datum `G'` of `G`
auxiliary data `(G̃', ξ̃')`: a central extension `G̃' → G'` by an induced torus `C̃'` with
simply connected derived group, an L-embedding `ξ̃' : 𝒢' → ᴸG̃'` and a character `λ̃'` of
`C̃'(𝔸)/C̃'(F)`. Since `G'` is quasi-split, so is `G̃'`: the inverse image in `G̃'` of a
Borel subgroup of `G'` defined over `F` is a Borel subgroup of `G̃'` defined over `F`.

The Library has two structures for these data over a realization `R` of a datum:

* `Realization.Auxiliary` (module `Langlands.Endoscopy.Global.Auxiliary`), without the
  condition that `G̃'` is quasi-split;
* `Realization.QuasiSplitAuxiliary` (module `Langlands.Endoscopy.Global.QuasiSplitAuxiliary`),
  with the same fields and the additional field `quasiSplit : ∀ i, IsQuasiSplit (H.component i).G`.

This module relates them.

## Declarations

In namespace `Langlands.Endoscopy.Global.Realization`:

* `QuasiSplitAuxiliary.toAuxiliary A : R.Auxiliary` forgets the field `quasiSplit`; every other
  field is copied. The lemmas `toAuxiliary_H`, `toAuxiliary_extension`,
  `toAuxiliary_kernelCharacter`, `toAuxiliary_embedding` record the copied fields, and
  `toAuxiliary_quasiSplit` says the components of `G̃'` of the forgotten data are quasi-split.
* The derived notions agree definitionally: `toAuxiliary_projection` (the projection
  `G̃' → G'`), `toAuxiliary_index`, `toAuxiliary_group`, `toAuxiliary_localIndex`,
  `toAuxiliary_localTarget`, `toAuxiliary_localProjection`,
  `toAuxiliary_localProjectionPoints`, `toAuxiliary_isImage` (strongly `G`-regular images),
  `toAuxiliary_isUnramifiedAt` and `toAuxiliary_isUnramifiedOutside` (unramified auxiliary
  data).
* `QuasiSplitAuxiliary.Central.toAuxiliary C : A.toAuxiliary.Central Z` carries the inverse
  image `Z̃'` of a central induced torus `Z` of `G`, with the extension of `λ̃'` to it, to the
  forgotten data; `Central.toAuxiliary_isTargetCharacter` says the condition
  `ζ̃' = λ̃'·(ζ ∘ (Z̃' → Z))` is the same for both.
* `Auxiliary.toQuasiSplit A h : R.QuasiSplitAuxiliary` adds the field `quasiSplit := h` to
  auxiliary data whose group `G̃'` is quasi-split. The two maps are inverse:
  `Auxiliary.toQuasiSplit_toAuxiliary` and `QuasiSplitAuxiliary.toAuxiliary_toQuasiSplit`
  (both by `rfl`), hence `QuasiSplitAuxiliary.toAuxiliary_injective`.
* `quasiSplitAuxiliaryEquiv : R.QuasiSplitAuxiliary ≃
  {A : R.Auxiliary // ∀ i, IsQuasiSplit (A.H.component i).G}`.

Everything in the module is proved; it states no unproved proposition.
