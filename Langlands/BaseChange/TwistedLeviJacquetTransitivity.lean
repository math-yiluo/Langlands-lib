import Langlands.BaseChange.TwistedLeviJacquet
import Langlands.Representation.Aubert.CutTransitionMaps
import Langlands.Representation.Parabolic.FlattenedJacquetComparisonProof

/-! # Self and iterated relative Jacquet quotients -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear

universe u v z

variable {E : Type v} [Field E] {n : ℕ} {B C D : BlockShape n}
  {W : Type z} [AddCommGroup W] [Module ℂ W]

/-- In the relative parabolic for the full Levi, the projection is the inclusion. -/
private theorem relProjection_self (p : relParabolic E B B) :
    relProjection E B B p = p.val := by
  have hp : relEmbedding E B B p = B.leviInParabolic E p.val := Subtype.ext rfl
  rw [relProjection_apply, hp, B.leviProjection_section]

private theorem relLeviSection_self (m : B.Levi E) :
    (relLeviSection (le_refl (B.parabolic E)) m).val = m :=
  (relProjection_self _).symm.trans (relProjection_section _ m)

/-- Relative coinvariants at the full Levi identify with the original
representation by sending each class to its representative. -/
def relJacquetSelf (ρ : Representation ℂ (B.Levi E) W) :
    (relJacquet (le_refl (B.parabolic E)) ρ).Equiv ρ := by
  let f := Jacquet.lift (ρ.comp (relParabolic E B B).subtype) (relProjection E B B).ker
    (LinearMap.id : W →ₗ[ℂ] W) (by
      intro p
      have hp : p.val.val = 1 := (relProjection_self p.val).symm.trans p.property
      ext x
      change ρ p.val.val x = x
      rw [hp, map_one, Module.End.one_apply])
  refine Representation.Equiv.mk
    { f with
      invFun := relJacquetMk B ρ
      left_inv := ?_
      right_inv := fun _ => rfl } ?_
  · intro q
    obtain ⟨x, rfl⟩ := Jacquet.mk_surjective (ρ.comp (relParabolic E B B).subtype)
      (relProjection E B B).ker q
    rfl
  · intro m
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Jacquet.mk_surjective (ρ.comp (relParabolic E B B).subtype)
      (relProjection E B B).ker q
    change f (relJacquet (le_refl (B.parabolic E)) ρ m (relJacquetMk B ρ x)) = _
    rw [relJacquet_mk]
    change ρ (relLeviSection (le_refl (B.parabolic E)) m).val x = ρ m x
    rw [relLeviSection_self]

@[simp]
theorem relJacquetSelf_mk (ρ : Representation ℂ (B.Levi E) W) (x : W) :
    relJacquetSelf ρ (relJacquetMk B ρ x) = x := rfl

variable (hCB : C.parabolic E ≤ B.parabolic E) (hDC : D.parabolic E ≤ C.parabolic E)

private theorem relLeviSection_comp_val (m : D.Levi E) :
    (relLeviSection hCB (relLeviSection hDC m).val).val =
      (relLeviSection (hDC.trans hCB) m).val := by
  apply B.leviEmbedding_injective E
  rw [relLeviSection_embedding, relLeviSection_embedding, relLeviSection_embedding]

private theorem mem_relKernel_iff (p : relParabolic E B C) :
    p ∈ (relProjection E B C).ker ↔ B.leviEmbedding E p.val ∈ C.unipotentSubgroup E := by
  constructor
  · intro hp
    exact ⟨relEmbedding E B C p, hp, rfl⟩
  · rintro ⟨q, hq, heq⟩
    have he : q = relEmbedding E B C p := Subtype.ext heq
    subst q
    exact hq

private def relKernelOfMem (g : B.Levi E)
    (hg : B.leviEmbedding E g ∈ C.unipotentSubgroup E) : (relProjection E B C).ker :=
  let p : relParabolic E B C := ⟨g, ((C.mem_unipotentSubgroup_iff E _).mp hg).1⟩
  ⟨p, (mem_relKernel_iff p).mpr hg⟩

private def middleKernelInclusion (p : (relProjection E B C).ker) :
    (relProjection E B D).ker :=
  relKernelOfMem p.val.val (Aubert.unipotentSubgroup_le_of_cuts_subset
    (cuts_subset_of_parabolic_le hDC) ((mem_relKernel_iff p.val).mp p.property))

private def innerKernelSection (p : (relProjection E C D).ker) :
    (relProjection E B D).ker :=
  relKernelOfMem (relLeviSection hCB p.val.val).val (by
    rw [relLeviSection_embedding]
    exact (mem_relKernel_iff p.val).mp p.property)

include hDC in
/-- Projection to the middle Levi sends the fine radical to the inner radical. -/
private theorem projection_mem_inner_unipotent (g : C.parabolic E)
    (hg : g.val ∈ D.unipotentSubgroup E) :
    C.leviEmbedding E (C.leviProjection E g) ∈ D.unipotentSubgroup E := by
  obtain ⟨Q, rfl⟩ := Aubert.exists_refinement_of_cuts_subset C D (cuts_subset_of_parabolic_le hDC)
  have hflat := Parabolic.flattenedUnipotentComparison E n C Q
  rw [← hflat] at hg ⊢
  obtain ⟨hp, hm⟩ := (Parabolic.mem_leviPreimage_iff E C _ g.val).mp hg
  have he : C.leviProjection E ⟨g.val, hp⟩ = C.leviProjection E g := rfl
  rw [he] at hm
  apply (Parabolic.mem_leviPreimage_iff E C _ _).mpr
  refine ⟨(C.leviInParabolic E (C.leviProjection E g)).property, ?_⟩
  change C.leviProjection E (C.leviInParabolic E (C.leviProjection E g)) ∈ _
  rwa [C.leviProjection_section]

variable (ρ : Representation ℂ (B.Levi E) W)

private def transitivityFirst :
    RelJacquetModule C ρ →ₗ[ℂ] RelJacquetModule D ρ :=
  Jacquet.lift (ρ.comp (relParabolic E B C).subtype) (relProjection E B C).ker
    (relJacquetMk D ρ) (by
      intro p
      apply LinearMap.ext
      intro x
      exact Jacquet.mk_apply_subgroup (ρ.comp (relParabolic E B D).subtype)
        (relProjection E B D).ker (middleKernelInclusion hDC p) x)

private def transitivityForward :
    RelJacquetModule D (relJacquet hCB ρ) →ₗ[ℂ] RelJacquetModule D ρ :=
  Jacquet.lift ((relJacquet hCB ρ).comp (relParabolic E C D).subtype)
    (relProjection E C D).ker (transitivityFirst hDC ρ) (by
      intro p
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := Jacquet.mk_surjective (ρ.comp (relParabolic E B C).subtype)
        (relProjection E B C).ker q
      exact Jacquet.mk_apply_subgroup (ρ.comp (relParabolic E B D).subtype)
        (relProjection E B D).ker (innerKernelSection hCB p) x)

private theorem transitivityForward_mk (x : W) :
    transitivityForward hCB hDC ρ
        (relJacquetMk D (relJacquet hCB ρ) (relJacquetMk C ρ x)) =
      relJacquetMk D ρ x := rfl

private def iteratedRelJacquetMk : W →ₗ[ℂ] RelJacquetModule D (relJacquet hCB ρ) :=
  (relJacquetMk D (relJacquet hCB ρ)).comp (relJacquetMk C ρ)

private theorem iteratedRelJacquetMk_surjective :
    Function.Surjective (iteratedRelJacquetMk (D := D) hCB ρ) :=
  (Jacquet.mk_surjective ((relJacquet hCB ρ).comp (relParabolic E C D).subtype)
    (relProjection E C D).ker).comp
    (Jacquet.mk_surjective (ρ.comp (relParabolic E B C).subtype) (relProjection E B C).ker)

include hDC in
private theorem iteratedRelJacquetMk_invariant (p : (relProjection E B D).ker) :
    iteratedRelJacquetMk (D := D) hCB ρ ∘ₗ (ρ.comp (relParabolic E B D).subtype) p.val =
      iteratedRelJacquetMk (D := D) hCB ρ := by
  apply LinearMap.ext
  intro x
  let p' : relParabolic E B C := ⟨p.val.val, hDC p.val.property⟩
  let m := relKernelOfMem (relProjection E B C p')
    (projection_mem_inner_unipotent hDC (relEmbedding E B C p')
      ((mem_relKernel_iff p.val).mp p.property))
  let s := relLeviSection hCB m.val.val
  let a : (relProjection E B C).ker := ⟨p' * s⁻¹, by
    change relProjection E B C (p' * s⁻¹) = 1
    rw [map_mul, map_inv, relProjection_section]
    change relProjection E B C p' * (relProjection E B C p')⁻¹ = 1
    exact mul_inv_cancel _⟩
  have hp : p.val.val = a.val.val * s.val := by
    have h : p' = a.val * s := by
      change p' = (p' * s⁻¹) * s
      simp
    exact congrArg Subtype.val h
  have ha : relJacquetMk C ρ (ρ p.val.val x) = relJacquetMk C ρ (ρ s.val x) := by
    rw [hp, map_mul, Module.End.mul_apply]
    exact Jacquet.mk_apply_subgroup (ρ.comp (relParabolic E B C).subtype)
      (relProjection E B C).ker a _
  change relJacquetMk D (relJacquet hCB ρ) (relJacquetMk C ρ (ρ p.val.val x)) = _
  rw [ha]
  exact Jacquet.mk_apply_subgroup ((relJacquet hCB ρ).comp (relParabolic E C D).subtype)
    (relProjection E C D).ker m (relJacquetMk C ρ x)

private def transitivityBackward :
    RelJacquetModule D ρ →ₗ[ℂ] RelJacquetModule D (relJacquet hCB ρ) :=
  Jacquet.lift (ρ.comp (relParabolic E B D).subtype) (relProjection E B D).ker
    (iteratedRelJacquetMk hCB ρ) (iteratedRelJacquetMk_invariant hCB hDC ρ)

private theorem transitivityForward_comp (m : D.Levi E) :
    transitivityForward hCB hDC ρ ∘ₗ relJacquet hDC (relJacquet hCB ρ) m =
      relJacquet (hDC.trans hCB) ρ m ∘ₗ transitivityForward hCB hDC ρ := by
  apply Representation.Coinvariants.hom_ext
  apply Representation.Coinvariants.hom_ext
  apply LinearMap.ext
  intro x
  change transitivityForward hCB hDC ρ
      (relJacquet hDC (relJacquet hCB ρ) m
        (relJacquetMk D (relJacquet hCB ρ) (relJacquetMk C ρ x))) =
    relJacquet (hDC.trans hCB) ρ m
      (transitivityForward hCB hDC ρ
        (relJacquetMk D (relJacquet hCB ρ) (relJacquetMk C ρ x)))
  simp only [relJacquet_mk, transitivityForward_mk, relLeviSection_comp_val]

private theorem transitivityBackward_forward (q : RelJacquetModule D (relJacquet hCB ρ)) :
    transitivityBackward hCB hDC ρ (transitivityForward hCB hDC ρ q) = q := by
  obtain ⟨y, rfl⟩ := Jacquet.mk_surjective ((relJacquet hCB ρ).comp (relParabolic E C D).subtype)
    (relProjection E C D).ker q
  obtain ⟨x, rfl⟩ := Jacquet.mk_surjective (ρ.comp (relParabolic E B C).subtype)
    (relProjection E B C).ker y
  rfl

private theorem transitivityForward_backward (q : RelJacquetModule D ρ) :
    transitivityForward hCB hDC ρ (transitivityBackward hCB hDC ρ q) = q := by
  obtain ⟨x, rfl⟩ := Jacquet.mk_surjective (ρ.comp (relParabolic E B D).subtype)
    (relProjection E B D).ker q
  rfl

/-- Successive unnormalized Jacquet quotients for nested Levi refinements identify
with the direct quotient by the full relative radical. -/
def relJacquetTransitivity :
    (relJacquet hDC (relJacquet hCB ρ)).Equiv (relJacquet (hDC.trans hCB) ρ) where
  toLinearEquiv :=
    { transitivityForward hCB hDC ρ with
      invFun := transitivityBackward hCB hDC ρ
      left_inv := transitivityBackward_forward hCB hDC ρ
      right_inv := transitivityForward_backward hCB hDC ρ }
  isIntertwining' := transitivityForward_comp hCB hDC ρ

@[simp]
theorem relJacquetTransitivity_mk (x : W) :
    relJacquetTransitivity hCB hDC ρ
        (relJacquetMk D (relJacquet hCB ρ) (relJacquetMk C ρ x)) =
      relJacquetMk D ρ x := rfl

variable {F : Type u} [CommRing F] [Algebra F E] (σ : E ≃ₐ[F] E)
  {ρ} (A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom))

theorem relJacquetSelf_twist (q : RelJacquetModule B ρ) :
    relJacquetSelf ρ (relJacquetSigmaIntertwiner σ (le_refl (B.parabolic E)) A q) =
      A (relJacquetSelf ρ q) := by
  obtain ⟨x, rfl⟩ := Jacquet.mk_surjective (ρ.comp (relParabolic E B B).subtype)
    (relProjection E B B).ker q
  rfl

set_option maxHeartbeats 800000 in
theorem relJacquetTransitivity_twist (q : RelJacquetModule D (relJacquet hCB ρ)) :
    relJacquetTransitivity hCB hDC ρ
        (relJacquetSigmaIntertwiner σ hDC (relJacquetSigmaIntertwiner σ hCB A) q) =
      relJacquetSigmaIntertwiner σ (hDC.trans hCB) A (relJacquetTransitivity hCB hDC ρ q) := by
  obtain ⟨x, hx⟩ := iteratedRelJacquetMk_surjective (D := D) hCB ρ q
  simp only [← hx, iteratedRelJacquetMk, LinearMap.comp_apply,
    relJacquetSigmaIntertwiner_mk, relJacquetTransitivity_mk]

end Langlands.BaseChange.TwistedLeviPaleyWiener
