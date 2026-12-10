import Langlands.Representation.Classification.CanonicalConstituents
import Langlands.Representation.Classification.SupercuspidalContragredientAux
import Langlands.Representation.Category.Subquotients

/-!
# Irreducible images as irreducible heads, transported along isomorphisms

If every nonzero intertwiner `X' → Y'` has an irreducible image and `X` has an
irreducible head, then for isomorphisms `X ≅ X'` and `Y ≅ Y'` the image of every
nonzero intertwiner `A : X → Y` is the irreducible head of `X`.
-/

noncomputable section

namespace Langlands.Classification

open CategoryTheory

universe uG uV uW

variable {G : Type uG} [Group G]

/-- A bijective intertwiner reflects irreducibility. -/
theorem isIrreducible_of_bijective_intertwiningMap
    {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (u : ρ.IntertwiningMap σ) (hu : Function.Bijective u)
    (hσ : Representation.IsIrreducible σ) : Representation.IsIrreducible ρ := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule] at hσ ⊢
  exact (LinearMap.isSimpleModule_iff_of_bijective
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ u) hu).mpr hσ

variable [TopologicalSpace G]

/-- The image of a nonzero intertwiner whose transport has irreducible image is the
irreducible head of a source that has one. -/
theorem isIrreducibleHead_range_of_iso
    {X Y X' Y' : SmoothRep.{0, uG, uV} ℂ G} (eX : X ≅ X') (eY : Y ≅ Y')
    (himage : ∀ f : X' ⟶ Y', f ≠ 0 → (SmoothRep.image f).IsIrreducible)
    (hhead : HasIrreducibleHead X.representation)
    (A : X.representation.IntertwiningMap Y.representation) (hA : A ≠ 0) :
    IsIrreducibleHead X.representation A.range.toRepresentation := by
  let eXe := SmoothRep.equivOfIso eX
  let eYe := SmoothRep.equivOfIso eY
  let g : X'.representation.IntertwiningMap Y'.representation :=
    eYe.toIntertwiningMap.comp (A.comp eXe.symm.toIntertwiningMap)
  let f : X' ⟶ Y' := SmoothRep.ofHom g
  have hf : f ≠ 0 := by
    intro hz
    apply hA
    ext x
    have hx := congrArg (fun k : X' ⟶ Y' => SmoothRep.hom k (eXe x)) hz
    change eYe (A (eXe.symm (eXe x))) = 0 at hx
    rw [Representation.Equiv.symm_apply_apply] at hx
    exact (map_eq_zero_iff eYe eYe.injective).mp hx
  have hI := himage f hf
  -- the image of `A` is equivalent to the image of its transport
  have hmem (y : Y) (hy : y ∈ A.range) : eYe y ∈ (SmoothRep.hom f).range := by
    obtain ⟨x, rfl⟩ := hy
    refine ⟨eXe x, ?_⟩
    change eYe (A (eXe.symm (eXe x))) = eYe (A x)
    rw [Representation.Equiv.symm_apply_apply]
  let u : A.range.toRepresentation.IntertwiningMap (SmoothRep.image f).representation :=
    { toLinearMap :=
        ((eYe.toIntertwiningMap.toLinearMap.comp A.range.toSubmodule.subtype).codRestrict
          (SmoothRep.hom f).range.toSubmodule (fun y => hmem y.1 y.2))
      isIntertwining' := by
        intro h
        ext y
        apply Subtype.ext
        exact congrArg (fun l : Y →ₗ[ℂ] Y' => l y.1) (eYe.toIntertwiningMap.isIntertwining' h) }
  have hu : Function.Bijective u := by
    constructor
    · intro y₁ y₂ hy
      apply Subtype.ext
      exact eYe.injective (congrArg Subtype.val hy)
    · rintro ⟨z, x', rfl⟩
      exact ⟨⟨A (eXe.symm x'), ⟨eXe.symm x', rfl⟩⟩, rfl⟩
  have hR : Representation.IsIrreducible A.range.toRepresentation :=
    isIrreducible_of_bijective_intertwiningMap u hu hI
  obtain ⟨W, _, _, π, hπ⟩ := hhead
  let q : X.representation.IntertwiningMap A.range.toRepresentation :=
    { toLinearMap := A.toLinearMap.rangeRestrict
      isIntertwining' := by
        intro h
        ext x
        exact congrArg (fun l : X →ₗ[ℂ] Y => l x) (A.isIntertwining' h) }
  have hq : Function.Surjective q := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  refine ⟨hR, q, hq, ?_⟩
  intro W' _ _ π' hπ' q' hq'
  exact (hπ.headKernel_eq π' hπ' q' hq').symm.trans
    (hπ.headKernel_eq A.range.toRepresentation hR q hq)

end Langlands.Classification
