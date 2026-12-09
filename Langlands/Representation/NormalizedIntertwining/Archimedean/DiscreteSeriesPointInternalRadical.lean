import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalPermutation

/-! # Inversion radicals for internal refinement permutations -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Geometric MeasureTheory
open private inversionRadical_entry from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalMatrices
open private measurePreserving_piUncurry from
  Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry

variable {N : ℕ} (B : BlockShape N) (R : BlockRefinement B)
  (σ : ∀ i, Equiv.Perm (Fin (R i).length))

local notation "u" => internalRefinementPermutation B R σ
local notation "τ" => BlockShape.blockPermutation (B.flatten R) u⁻¹
local notation "τᵢ" => fun i => BlockShape.blockPermutation (R i) (σ i)⁻¹

private theorem internalBlockPermutation_symm_index (i : Fin B.length) (a : Fin (B.size i)) :
    (τ).symm (B.index i a) = B.index i (((τᵢ) i).symm a) := by
  rw [internalRefinementPermutation_inv, blockPermutation_internalRefinementPermutation,
    Equiv.symm_apply_eq, blockPermOf_index, Equiv.apply_symm_apply]

private theorem isInversionRoot_internal_same (i : Fin B.length) (a b : Fin (B.size i)) :
    IsInversionRoot τ (B.index i a, B.index i b) ↔ IsInversionRoot ((τᵢ) i) (a, b) := by
  change (B.index i a < B.index i b ∧ (τ).symm (B.index i b) < (τ).symm (B.index i a)) ↔
    (a < b ∧ ((τᵢ) i).symm b < ((τᵢ) i).symm a)
  rw [internalBlockPermutation_symm_index, internalBlockPermutation_symm_index]
  exact and_congr (index_strictMono B i).lt_iff_lt (index_strictMono B i).lt_iff_lt

private theorem eq_of_isInversionRoot_internal {i j : Fin B.length}
    {a : Fin (B.size i)} {b : Fin (B.size j)} (h : IsInversionRoot τ (B.index i a, B.index j b)) :
    i = j := by
  change B.index i a < B.index j b ∧ (τ).symm (B.index j b) < (τ).symm (B.index i a) at h
  rw [internalBlockPermutation_symm_index, internalBlockPermutation_symm_index] at h
  exact le_antisymm (Unnormalized.le_of_index_lt B a b h.1)
    (Unnormalized.le_of_index_lt B _ _ h.2)

private def internalInversionRoot (q : Σ i, InversionRoot ((τᵢ) i)) : InversionRoot τ :=
  ⟨(B.index q.1 q.2.val.1, B.index q.1 q.2.val.2),
    (isInversionRoot_internal_same B R σ q.1 _ _).mpr q.2.property⟩

private def internalInversionRootEquiv : (Σ i, InversionRoot ((τᵢ) i)) ≃ InversionRoot τ :=
  Equiv.ofBijective (internalInversionRoot B R σ) ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have ha := B.indexEquiv.injective (congrArg (fun q : InversionRoot τ => q.val.1) h)
    have hb := B.indexEquiv.injective (congrArg (fun q : InversionRoot τ => q.val.2) h)
    change (⟨i, a.val.1⟩ : Σ l, Fin (B.size l)) = ⟨j, b.val.1⟩ at ha
    change (⟨i, a.val.2⟩ : Σ l, Fin (B.size l)) = ⟨j, b.val.2⟩ at hb
    have hij := congrArg Sigma.fst ha
    change i = j at hij
    subst j
    have hab : a = b := Subtype.ext (Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp ha).2)
      (eq_of_heq (Sigma.mk.inj_iff.mp hb).2))
    subst b
    rfl, by
    rintro ⟨⟨a, b⟩, h⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective a
    obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective b
    have hij := eq_of_isInversionRoot_internal B R σ h
    subst j
    exact ⟨⟨i, ⟨(a, b), (isInversionRoot_internal_same B R σ i a b).mp h⟩⟩, rfl⟩⟩

/-- The fine inversion coordinates are indexed by the inner inversion coordinates. -/
def internalInversionCoordinatesEquiv :
    (Σ i, InversionCoordinates (R i) (σ i)) ≃ InversionCoordinates (B.flatten R) u :=
  (Equiv.sigmaCongrRight (fun i => Unnormalized.inversionCoordinatesEquiv (R i) (σ i))).trans
    ((internalInversionRootEquiv B R σ).trans
      (Unnormalized.inversionCoordinatesEquiv (B.flatten R) u).symm)

private theorem internalInversionCoordinatesEquiv_root (i : Fin B.length)
    (q : InversionRoot ((τᵢ) i)) :
    (Unnormalized.inversionCoordinatesEquiv (B.flatten R) u
      (internalInversionCoordinatesEquiv B R σ
        ⟨i, (Unnormalized.inversionCoordinatesEquiv (R i) (σ i)).symm q⟩)).val =
      (B.index i q.val.1, B.index i q.val.2) := by
  unfold internalInversionCoordinatesEquiv
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sigmaCongrRight_apply]
  rfl

variable {F : Type} [RCLike F]

/-- The fine inversion radical is the Levi embedding of the inner radicals. -/
theorem inversionRadical_internalRefinementPermutation
    (x : InversionCoordinates (B.flatten R) u → F) :
    inversionRadical F (B.flatten R) u x = B.leviEmbedding F
      (fun i => inversionRadical F (R i) (σ i)
        (fun q => x (internalInversionCoordinatesEquiv B R σ ⟨i, q⟩))) := by
  let g : B.Levi F := fun i => inversionRadical F (R i) (σ i)
    (fun q => x (internalInversionCoordinatesEquiv B R σ ⟨i, q⟩))
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective a
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective b
  change inversionRadical F (B.flatten R) u x (B.index i a) (B.index j b) =
    B.leviEmbedding F g (B.index i a) (B.index j b)
  rw [inversionRadical_entry]
  by_cases hij : i = j
  · subst j
    rw [BlockShape.leviEmbedding_apply_same]
    change _ = inversionRadical F (R i) (σ i) _ a b
    rw [inversionRadical_entry]
    have hr := isInversionRoot_internal_same B R σ i a b
    by_cases h : IsInversionRoot ((τᵢ) i) (a, b)
    · rw [dite_eq_left (hr.mpr h), dite_eq_left h]
      apply congrArg x
      apply (Unnormalized.inversionCoordinatesEquiv (B.flatten R) u).injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply]
      exact (internalInversionCoordinatesEquiv_root B R σ i ⟨(a, b), h⟩).symm
    · rw [dite_eq_right (h ∘ hr.mp), dite_eq_right h]
      simp only [(B.index i).injective.eq_iff]
  · rw [BlockShape.leviEmbedding_apply_ne _ F g a b hij]
    have hne : B.index i a ≠ B.index j b :=
      fun h => hij (congrArg Sigma.fst (B.indexEquiv.injective h))
    rw [dite_eq_right (fun h => hij (eq_of_isInversionRoot_internal B R σ h)), ite_eq_right hne]

section Measure

variable (F : Type) [MeasurableSpace F]

/-- Read the fine coordinate functions separately in each outer block. -/
def internalInversionCoordinateFunctions :
    (InversionCoordinates (B.flatten R) u → F) ≃ᵐ (∀ i, InversionCoordinates (R i) (σ i) → F) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Σ i, InversionCoordinates (R i) (σ i) => F)
    (internalInversionCoordinatesEquiv B R σ).symm).trans
      (MeasurableEquiv.piCurry (fun (i : Fin B.length) (_ : InversionCoordinates (R i) (σ i)) => F))

@[simp] theorem internalInversionCoordinateFunctions_symm_apply
    (x : ∀ i, InversionCoordinates (R i) (σ i) → F) (i : Fin B.length)
    (q : InversionCoordinates (R i) (σ i)) :
    (internalInversionCoordinateFunctions B R σ F).symm x
      (internalInversionCoordinatesEquiv B R σ ⟨i, q⟩) = x i q := by
  change x ((internalInversionCoordinatesEquiv B R σ).symm
    (internalInversionCoordinatesEquiv B R σ ⟨i, q⟩)).1
    ((internalInversionCoordinatesEquiv B R σ).symm
      (internalInversionCoordinatesEquiv B R σ ⟨i, q⟩)).2 = _
  rw [Equiv.symm_apply_apply]

/-- The inner coordinate measures retain the scale of the fine product measure. -/
theorem measurePreserving_internalInversionCoordinateFunctions (μ : Measure F) [SigmaFinite μ] :
    MeasurePreserving (internalInversionCoordinateFunctions B R σ F)
      (Measure.pi fun _ : InversionCoordinates (B.flatten R) u => μ)
      (Measure.pi fun i => Measure.pi fun _ : InversionCoordinates (R i) (σ i) => μ) :=
  (measurePreserving_piUncurry μ).symm.comp (measurePreserving_piCongrLeft
    (fun _ : Σ i, InversionCoordinates (R i) (σ i) => μ)
    (internalInversionCoordinatesEquiv B R σ).symm)

end Measure

/-- Fine inversion radicals split as a product of inner radicals in measure-preserving coordinates. -/
def InternalRefinementRadicalStatement : Prop :=
  ∀ (F : Type) [RCLike F] [MeasurableSpace F] (μ : Measure F) [SigmaFinite μ]
    (N : ℕ) (B : BlockShape N) (R : BlockRefinement B)
    (σ : ∀ i, Equiv.Perm (Fin (R i).length)),
    let fine := internalRefinementPermutation B R σ
    let e := internalInversionCoordinateFunctions B R σ F
    MeasurePreserving e (Measure.pi fun _ : InversionCoordinates (B.flatten R) fine => μ)
      (Measure.pi fun i => Measure.pi fun _ : InversionCoordinates (R i) (σ i) => μ) ∧
    ∀ x : InversionCoordinates (B.flatten R) fine → F,
      inversionRadical F (B.flatten R) fine x = B.leviEmbedding F
        (fun i => inversionRadical F (R i) (σ i) (e x i))

theorem internalRefinementRadical : InternalRefinementRadicalStatement := by
  intro F _ _ μ _ N B R σ fine e
  refine ⟨measurePreserving_internalInversionCoordinateFunctions B R σ F μ, fun x => ?_⟩
  rw [inversionRadical_internalRefinementPermutation]
  apply congrArg (B.leviEmbedding F)
  funext i
  apply congrArg (inversionRadical F (R i) (σ i))
  funext q
  have h := internalInversionCoordinateFunctions_symm_apply B R σ F (e x) i q
  change e.symm (e x) (internalInversionCoordinatesEquiv B R σ ⟨i, q⟩) = e x i q at h
  rwa [MeasurableEquiv.symm_apply_apply] at h

end Langlands.NormalizedIntertwining.Archimedean
