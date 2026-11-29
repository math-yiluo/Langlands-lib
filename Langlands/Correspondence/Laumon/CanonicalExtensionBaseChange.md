# The canonical extension and finite extensions of the ground field

Module `Langlands.Correspondence.Laumon.CanonicalExtensionBaseChange`, namespace
`Langlands.Henniart.Laumon`.

- `fieldMonodromyEquivRestrict`: let `j : K → L` be a map of fields, `ι : Ω → Ω_L` an extension
  of `j` to separable closures, and `res : Gal(Ω_L/L) → Gal(Ω/K)` a homomorphism with
  `ι ∘ res τ = τ ∘ ι`. For a lisse sheaf `G` on `Spec K`, the field monodromy of the pullback of
  `G` to `Spec L` is equivalent to the restriction along `res` of the field monodromy of `G`.
  This is the change-of-field comparison `fieldMonodromyBaseChange_commutes` (module
  `Langlands.Correspondence.Laumon.FieldMonodromyBaseChange`) applied to `σ = res τ`.
- `Langlands.FiniteRepresentation.Equiv.restrict`: an equivalence of representations restricts
  along a homomorphism.
- `fieldMonodromyEquivGmBaseChange`: take compatible base-change data `j`, `ι`, `res`
  (`IsEndGaloisBaseChange`) and a lisse sheaf `F` on `𝔾_{m,k}`. The local monodromy at `e` over
  `k₁` of the pullback of `F` along `gmBaseChange k k₁` is the restriction along `res` of the
  local monodromy of `F` at `e`. The base-change square `puncturedEndToGm_comp_gmBaseChange_of_coefficients`
  (module `Langlands.Correspondence.Laumon.EndBaseChange`) and `lisseUpperStarCompIso` identify
  the two pullbacks to the punctured end trait over `k₁`. `fieldMonodromyEquivRestrict` then
  compares the field monodromies.
- `canonicalExtension_upperStar_gmBaseChange`: for compatible base-change data, the restriction
  of `V` along `res` is continuous. Assume `r` and `r₁` retract the local monodromy maps over `k`
  and `k₁`, and the kernel of `r₁` is contained in the special cover kernel over `k₁`. If the
  pullback along `gmBaseChange k k₁` of the canonical extension of `V` is special over `k₁`, it
  is isomorphic to the canonical extension over `k₁` of the restriction of `V`. Its local
  monodromy is the restriction of that of the canonical extension, hence of `V`
  (`canonicalExtension_localMonodromy`), and the uniqueness `nonempty_iso_canonicalExtension`
  over `k₁` applies.

The speciality of the pullback is a hypothesis of the last theorem; this module does not prove
it. All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
