import Langlands.Representation.RealReductive.VoganBottomCrossing
import Langlands.Representation.RealReductive.CompactNumeratorDenominator
import Langlands.Representation.RealReductive.CompactCartanShiftCasimir

/-! # Compact adjoint degrees at a simple reflection -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup
open VoganLieResolution
open private reflect_other from Langlands.Representation.RealReductive.CompactNumeratorDenominator
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {T : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (T →ₗ[ℝ] ℂ)}
local notation "W" => (T →ₗ[ℝ] ℂ)
local notation "P" => R.compactPositiveRoots Δ

/-- A compact Cartan direction weakly positive on the chosen positive compact roots. -/
def InCompactChamber (Δ : Set (T →ₗ[ℝ] ℂ)) (D : T) : Prop :=
  ∀ β ∈ R.compactPositiveRoots Δ, 0 ≤ (β D).im

theorem reflect_im (α β : W) (D : T) :
    (β (R.rootReflection T α D)).im =
      (β D).im - R.compactCartanCorootEvaluation α β * (α D).im := by
  rw [R.rootReflection_apply,map_sub,map_smul,Complex.sub_im,
    R.compactCartanCorootEvaluation_apply]
  simp only [rootPairing,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
  ring

theorem reflect_im_weight (α β : W) (D : T) :
    (β (R.rootReflection T α D)).im = (R.compactCartanReflectWeight α β D).im := by
  rw [R.reflect_im,R.compactCartanReflectWeight_apply,LinearMap.sub_apply,LinearMap.smul_apply]
  simp [Complex.real_smul]

variable [ConnectedSpace G] (ht : R.IsCompactCartan T) (hd : R.IsPositiveSystem T Δ)
  {D : T} (hD : R.InCompactChamber Δ D) {α : T →ₗ[ℝ] ℂ} (ha : IsSimpleRoot (R.compactPositiveRoots Δ) α)
local notation "S" => R.compactPositiveRootsFinset ht hd
local notation "X" => R.rootReflection T α D

omit [ConnectedSpace G] in
include ht hd hD in
private theorem pos_mem {β : W} (hb : R.IsCompactRoot T β) (hp : 0 < (β D).im) : β ∈ P := by
  obtain ⟨Y,hY,rfl⟩ := hd
  have hn : (β Y).im ≠ 0 := fun e => hY β hb.1
    (Complex.ext ((compactCartanRootNegation R T ht β hb.1).1 Y) e)
  rcases lt_or_gt_of_ne hn with h|h
  · have hn' := (R.isCompactRoot_neg_iff ht β).mpr hb
    have hl := hD (-β) ⟨⟨hn'.1,by simpa using h⟩,hn'⟩
    simp only [LinearMap.neg_apply,Complex.neg_im] at hl
    linarith
  · exact ⟨⟨hb.1,h⟩,hb⟩

include ht hd hD ha in
private theorem pos_neg_eq {β : W} (hb : R.IsCompactRoot T β) (hp : 0 < (β D).im)
    (hn : (β (X)).im < 0) : β = α := by
  classical
  by_contra h
  have hmem := (R.mem_compactPositiveRootsFinset ht hd).mpr (R.pos_mem ht hd hD hb hp)
  have hr := reflect_other R ht hd ha β (Finset.mem_erase.mpr ⟨h,hmem⟩)
  rw [R.reflect_im_weight] at hn
  exact hn.not_ge (hD _ ((R.mem_compactPositiveRootsFinset ht hd).mp (Finset.mem_erase.mp hr).2))

omit [ConnectedSpace G] in
private theorem one_root_sum {I : Type i} [Fintype I] (β : I → W) (a : W) (ha : a ≠ 0)
    (hu : ∀ i j, β i = β j → β i ≠ 0 → i = j) (t : ℝ) (ht : 0 ≤ t)
    [DecidableEq (W)] : (∑ i, if β i = a then t else 0) ≤ t := by
  by_cases h : ∃ i, β i = a
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i,ite_eq_left hi]
    · intro j _ hne
      exact ite_eq_right (show β j ≠ a from fun e => hne (hu j i (e.trans hi.symm) (by rw [e]; exact ha)))
    · simp
  · simp only [not_exists] at h
    simpa [h] using ht

include ht hd hD ha in
theorem crossingSum_simple {I : Type i} [Fintype I] (β : I → W)
    (hb : ∀ i, β i ≠ 0 → R.IsCompactRoot T (β i))
    (hu : ∀ i j, β i = β j → β i ≠ 0 → i = j) :
    crossingSum (fun i => (β i D).im) (fun i => (β i (X)).im) ≤ (α D).im := by
  classical
  have hp := hD α ha.1
  have ha0 := ha.1.2.1.1
  have he : (α (X)).im = -(α D).im := by
    rw [R.reflect_im_weight,R.compactCartanReflectWeight_self ht ha.1.2.1,
      LinearMap.neg_apply,Complex.neg_im]
  have hbound (i : I) : (if (β i D).im * (β i (X)).im < 0 then |(β i (X)).im| else 0) ≤
      (if β i = α then (α D).im else 0) + (if β i = -α then (α D).im else 0) := by
    split
    next hi =>
      have hn : β i ≠ 0 := by intro h; simp [h] at hi
      rcases mul_neg_iff.mp hi with ⟨h,h'⟩|⟨h,h'⟩
      · have hi' := R.pos_neg_eq ht hd hD ha (hb i hn) h h'
        rw [ite_eq_left hi',hi',he,abs_neg,abs_of_nonneg hp]
        exact le_add_of_nonneg_right (by split <;> simp [hp])
      · have hi' : β i = -α := neg_eq_iff_eq_neg.mp
          (R.pos_neg_eq ht hd hD ha ((R.isCompactRoot_neg_iff ht _).mpr (hb i hn))
            (by simpa using h) (by simpa using h'))
        rw [ite_eq_left hi',hi',LinearMap.neg_apply,Complex.neg_im,he,neg_neg,abs_of_nonneg hp]
        exact le_add_of_nonneg_left (by split <;> simp [hp])
    next => exact add_nonneg (by split <;> simp [hp]) (by split <;> simp [hp])
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hbound i
  rw [Finset.sum_add_distrib] at hs
  unfold crossingSum
  linarith only [hs,one_root_sum R β α ha0 hu _ hp,one_root_sum R β (-α) (neg_ne_zero.mpr ha0) hu _ hp]

end Langlands.RealReductive.RealReductiveGroup
