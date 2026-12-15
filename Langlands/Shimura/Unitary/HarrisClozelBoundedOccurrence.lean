import Langlands.TraceFormula.RestrictedTensor.UnitaryOccurrence
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

/-! # Passing local occurrences through a larger factor -/

noncomputable section

open Langlands.Archimedean Langlands.TraceFormula Langlands.TraceFormula.IsotypicTrace

namespace Langlands.Shimura.HarrisClozel

variable {M A G : Type} [Group M] [Group A] [Group G]
  {E H V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Existence of a nonzero bounded intertwiner into the restriction along `ι`. -/
def HasBoundedOccurrence (π : A →* (E →L[ℂ] E)) (ι : M →* A) (σ : M →* (H →L[ℂ] H)) : Prop :=
  ∃ J : boundedIntertwiners σ (π.comp ι), J.val ≠ 0

namespace HasBoundedOccurrence
variable {π : A →* (E →L[ℂ] E)} {ι : M →* A} {σ : M →* (H →L[ℂ] H)}
  {κ : G →* M} {ρ : G →* (V →L[ℂ] V)}

theorem of_isometry [Nontrivial H] (J : H →ₗᵢ[ℂ] E) (hj : ∀ g x, J (σ g x) = π (ι g) (J x)) :
    HasBoundedOccurrence π ι σ := by
  refine ⟨⟨J.toContinuousLinearMap, hj⟩, ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  intro he
  apply hx
  apply J.injective
  rw [map_zero]
  exact DFunLike.congr_fun he x

/-- An isometric inclusion of the middle representation carries the local occurrence along. -/
theorem map (h : HasBoundedOccurrence σ κ ρ) (J : H →ₗᵢ[ℂ] E)
    (hj : ∀ g x, J (σ g x) = π (ι g) (J x)) : HasBoundedOccurrence π (ι.comp κ) ρ := by
  obtain ⟨T, ht⟩ := h
  refine ⟨⟨J.toContinuousLinearMap.comp T.val, fun g x => ?_⟩, ?_⟩
  · change J (T.val (ρ g x)) = π (ι (κ g)) (J (T.val x))
    rw [T.property]
    exact hj _ _
  · intro he
    apply ht
    ext1 x
    apply J.injective
    rw [zero_apply, map_zero]
    exact DFunLike.congr_fun he x

/-- Changing the inclusion by an inner conjugacy preserves occurrence. -/
theorem conjugate (h : HasBoundedOccurrence π ι σ) (ι' : M →* A) (a : A)
    (ha : ∀ g, a * ι g = ι' g * a) : HasBoundedOccurrence π ι' σ := by
  obtain ⟨J, hj⟩ := h
  refine ⟨⟨(π a).comp J.val, fun g x => ?_⟩, ?_⟩
  · change π a (J.val (σ g x)) = π (ι' g) (π a (J.val x))
    rw [J.property, MonoidHom.comp_apply, ← mul_apply_eq_comp, ← map_mul, ha, map_mul]
    rfl
  · intro he
    apply hj
    ext1 x
    have hz : π a (J.val x) = 0 := DFunLike.congr_fun he x
    have hz' := congrArg (π a⁻¹) hz
    rw [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at hz'
    exact hz'

/-- If `π` is irreducible and the image of `ι` and its centralizer generate the group,
any local occurrence along `ι ∘ κ` descends to the middle representation `σ`. -/
theorem inside [CompleteSpace E] [CompleteSpace H]
    (h : HasBoundedOccurrence π ι σ) (hd : HasBoundedOccurrence π (ι.comp κ) ρ)
    (hsplit : ∀ a, ∃ y c, a = ι y * c ∧ ∀ y', ι y' * c = c * ι y')
    (hirr : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
      (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (hu : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y)
    (hv : ∀ a x y, inner ℂ (σ a x) (σ a y) = inner ℂ x y) : HasBoundedOccurrence σ κ ρ := by
  obtain ⟨I, hi⟩ := h
  obtain ⟨D, hD⟩ := hd
  have hspan := RestrictedTensor.span_boundedIntertwiners_eq_top π ι σ hsplit hirr I hi
  by_contra hnone
  apply hD
  ext1 x
  let L := innerSL ℂ (D.val x)
  have hk : (⊤ : Submodule ℂ E) ≤ L.ker := by
    rw [← hspan]
    apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨T, y, rfl⟩
    have ha := adjoint_mem_boundedIntertwiners σ (π.comp ι) hv (fun g => hu (ι g)) T
    let B : boundedIntertwiners ρ (σ.comp κ) := ⟨T.val.adjoint.comp D.val, fun g z => by
      change T.val.adjoint (D.val (ρ g z)) = σ (κ g) (T.val.adjoint (D.val z))
      rw [D.property]
      exact ha (κ g) _⟩
    have hb : B.val = 0 := Classical.byContradiction fun hn => hnone ⟨B, hn⟩
    have hz : T.val.adjoint (D.val x) = 0 := DFunLike.congr_fun hb x
    change inner ℂ (D.val x) (T.val y) = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, hz, inner_zero_left]
  exact inner_self_eq_zero.mp (hk (Submodule.mem_top (x := D.val x)))

/-- In particular the local occurrence persists inside each nonzero closed subspace
stable under the middle group. -/
theorem inside_subspace [CompleteSpace E]
    (hd : HasBoundedOccurrence π (ι.comp κ) ρ)
    (hsplit : ∀ a, ∃ y c, a = ι y * c ∧ ∀ y', ι y' * c = c * ι y')
    (hirr : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
      (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (hu : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y)
    (S : Submodule ℂ E) (hne : S ≠ ⊥) (hc : IsClosed (S : Set E))
    (hs : ∀ a, ∀ x ∈ S, π (ι a) x ∈ S) :
    ∃ J : V →L[ℂ] S, J ≠ 0 ∧ ∀ g x, (J (ρ g x) : E) = π (ι (κ g)) (J x) := by
  let _ := hc.completeSpace_coe
  let τ := restrictAction (π.comp ι) S hs
  have h : HasBoundedOccurrence π ι τ := by
    refine ⟨⟨S.subtypeL, fun _ _ => rfl⟩, ?_⟩
    obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    intro he
    change S.subtypeL = 0 at he
    exact hx' (congrArg (fun B : S →L[ℂ] E => B ⟨x, hx⟩) he)
  obtain ⟨J, hJ⟩ := h.inside hd hsplit hirr hu
    (restrictAction_inner _ _ _ fun g => hu (ι g))
  exact ⟨J.val, hJ, fun g x => congrArg Subtype.val (J.property g x)⟩

end HasBoundedOccurrence
end Langlands.Shimura.HarrisClozel
