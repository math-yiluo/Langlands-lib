import Langlands.Representation.RealReductive.ZuckermanPairedEnumeration

/-! # Opposite weight bases for the relative quotient -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean Langlands.Algebra.HarishChandra Module CochainFamily

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V I : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {s : LieSubalgebra ℂ L} {σ : L →ₗ⋆[ℂ] L}

/-- A basis modulo the relative subalgebra lifted to pairs of opposite nonzero
weight vectors exchanged by conjugation. -/
structure OppositeBasis (s : LieSubalgebra ℂ L) (σ : L →ₗ⋆[ℂ] L) (I : Type*) where
  vec : I ⊕ I → L
  α : I → s →ₗ[ℂ] ℂ
  basis : Basis (I ⊕ I) ℂ (L ⧸ s.toSubmodule)
  lift : ∀ i, s.toSubmodule.mkQ (vec i) = basis i
  weight : ∀ i (H : s), ⁅(H : L), vec i⁆ = oppositeWeights α i H • vec i
  nonzero : ∀ i, α i ≠ 0
  swap_left : ∀ i, σ (vec (.inl i)) = vec (.inr i)
  swap_right : ∀ i, σ (vec (.inr i)) = vec (.inl i)

namespace OppositeBasis

variable (D : OppositeBasis s σ I)

abbrev X (i : I) := D.vec (.inl i)
abbrev Y (i : I) := D.vec (.inr i)

theorem quotient_weight (i : I ⊕ I) (H : s) :
    quotientAd s H (D.basis i) = oppositeWeights D.α i H • D.basis i := by
  rw [← D.lift, quotientAd_mkQ, D.weight, map_smul]

theorem weight_ne (i : I ⊕ I) : oppositeWeights D.α i ≠ 0 := by
  cases i with
  | inl i => exact D.nonzero i
  | inr i => exact neg_ne_zero.mpr (D.nonzero i)

private theorem coord_zero (Z : L) (χ : s →ₗ[ℂ] ℂ) (hZ : ∀ H : s, ⁅(H : L), Z⁆ = χ H • Z)
    (i : I ⊕ I) (hi : χ ≠ oppositeWeights D.α i) : D.basis.coord i (s.toSubmodule.mkQ Z) = 0 := by
  classical
  by_contra hn
  apply hi
  apply LinearMap.ext
  intro H
  have he : (D.basis.coord i).comp (quotientAd s H) = oppositeWeights D.α i H • D.basis.coord i := by
    apply D.basis.ext
    intro j
    by_cases h : j = i
    · subst j; rw [LinearMap.comp_apply, D.quotient_weight, map_smul, LinearMap.smul_apply]
    simp [D.quotient_weight, h]
  have h := LinearMap.congr_fun he (s.toSubmodule.mkQ Z)
  rw [LinearMap.comp_apply, quotientAd_mkQ, hZ, map_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul] at h
  exact mul_right_cancel₀ hn h

variable [Fintype I]

/-- Argument list in consecutive conjugate pairs. -/
def args := pairArgs D.X D.Y (Finset.univ : Finset I).toList

theorem mem_args (Z : L) : Z ∈ D.args ↔ ∃ i, D.vec i = Z := by
  simp only [args, pairArgs, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨.inl i, h.symm⟩
    · exact ⟨.inr i, h.symm⟩
  · rintro ⟨i | i, rfl⟩
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩

private theorem span_of_coords (Z : L) (S : Set L)
    (h : ∀ i, D.basis.coord i (s.toSubmodule.mkQ Z) ≠ 0 → D.vec i ∈ S) :
    Z ∈ s.toSubmodule ⊔ Submodule.span ℂ S := by
  let c (i : I ⊕ I) := D.basis.coord i (s.toSubmodule.mkQ Z)
  let W := ∑ i, c i • D.vec i
  have hw : W ∈ Submodule.span ℂ S := by
    apply Submodule.sum_mem
    intro i _
    by_cases hi : c i = 0
    · simp [hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (h i hi))
  have he : s.toSubmodule.mkQ W = s.toSubmodule.mkQ Z := by
    unfold W
    simp only [map_sum, map_smul, D.lift]
    exact D.basis.sum_repr _
  refine Submodule.mem_sup.mpr ⟨Z-W, ?_, W, hw, sub_add_cancel _ _⟩
  apply (Submodule.Quotient.mk_eq_zero s.toSubmodule).mp
  change s.toSubmodule.mkQ (Z-W) = 0
  rw [map_sub, he, sub_self]

theorem spans : s.toSubmodule ⊔ Submodule.span ℂ {Z | Z ∈ D.args} = ⊤ := by
  apply top_unique
  intro Z _
  exact D.span_of_coords Z _ fun i _ => (D.mem_args _).mpr ⟨i, rfl⟩

theorem good : IsBracketList s D.args := by
  intro X hx Y hy
  obtain ⟨i, rfl⟩ := (D.mem_args X).mp hx
  obtain ⟨j, rfl⟩ := (D.mem_args Y).mp hy
  have hw (H : s) : ⁅(H : L), ⁅D.vec i, D.vec j⁆⁆ =
      (oppositeWeights D.α i + oppositeWeights D.α j) H • ⁅D.vec i, D.vec j⁆ := by
    rw [leibniz_lie, D.weight, D.weight, smul_lie, lie_smul, LinearMap.add_apply, add_smul]
  apply D.span_of_coords
  intro k hk
  have he : oppositeWeights D.α i + oppositeWeights D.α j = oppositeWeights D.α k :=
    Classical.byContradiction fun h => hk (D.coord_zero _ _ hw k h)
  have hi : Function.Injective D.vec := fun a b h => D.basis.injective (by rw [← D.lift, ← D.lift, h])
  refine ⟨(D.mem_args _).mpr ⟨k, rfl⟩, fun h => D.weight_ne j ?_, fun h => D.weight_ne i ?_⟩
  · rw [hi h] at he
    exact add_eq_left.mp he
  · rw [hi h] at he
    exact add_eq_right.mp he

/-- The normalized Euler count of the dimensions of the coefficient weights. -/
def euler (d : (s →ₗ[ℂ] ℂ) → ℤ) := pairedEuler D.α d Finset.univ.toList 0

/-- The iterated difference of signatures of coefficient weights. -/
def difference (n : (s →ₗ[ℂ] ℂ) → ℤ) := pairedDifference D.α n Finset.univ.toList 0

variable [FiniteDimensional ℂ L]

/-- The exterior pairing is positive after reversal if the signed count bounds
the normalized Euler count and cohomology is concentrated in the middle. -/
theorem positive (P : ExteriorPairing π s) (hσ : P.σ = σ) (hargs : P.args = D.args)
    (n : (s →ₗ[ℂ] ℂ) → ℤ)
    (hf : ∀ χ : s →ₗ[ℂ] ℂ, FiniteDimensional ℂ (lieHomWeightSpace π χ))
    (hb : ∀ (χ : s →ₗ[ℂ] ℂ) (a : ℤ), a = 1 ∨ a = -1 →
      PositiveBound (fun v : lieHomWeightSpace π χ => a * (P.B v.val v.val).re) (a * n χ))
    (hv : ∀ i, i ≠ Fintype.card I → Subsingleton (relativeLieAlgebraCohomology π s i))
    (hd : D.euler (fun χ => finrank ℂ (lieHomWeightSpace π χ)) ≤ D.difference n)
    (x : relativeLieAlgebraCohomology π s (Fintype.card I)) (hx : x ≠ 0) :
    0 < (reversalSign (Fintype.card I) * P.pairing (Fintype.card I) (Fintype.card I) x x).re := by
  let l := (Finset.univ : Finset I).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have he (i : I) : i ∈ l := by simp [l]
  let m := max (finrank ℂ L) (Fintype.card (I ⊕ I))
  have hm : Fintype.card (I ⊕ I) ≤ m := le_max_right _ _
  have hq : Fintype.card I ≤ m := le_trans (by rw [Fintype.card_sum]; omega) hm
  have ht := subsingleton_relativeCochains π s (m+1) (Nat.lt_succ_of_le (le_max_left _ _))
  let : LinearOrder (I ⊕ I) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hc (i : ℕ) := (cochain_weight_formula π s i D.basis (oppositeWeights D.α) D.quotient_weight hf).1
  let (i : Fin (m+1)) : FiniteDimensional ℂ (relativeCochains π s i.val) := hc _
  have hr := total_rank_paired π s D.basis D.α D.quotient_weight hf l hl he m hm
  have hr' := cohomology_rank_paired π s D.basis D.α D.quotient_weight hf l hl he m hm ht
    (by simpa only [l, Finset.length_toList, Finset.card_univ] using hv)
  apply P.positive_of_total hc ht (n := D.difference n) _ (hr'.trans_le hd) hq x hx
  unfold ExteriorPairing.totalValue
  rw [hσ, hargs]
  exact positiveBound_reversed π s σ P.B D.X D.Y D.α n D.swap_left D.swap_right
    (fun i => D.weight (.inl i)) (fun i => D.weight (.inr i)) hf hb l D.spans
    (totalFamily π s m) (totalFamily_injective π s m) (totalFamily_horizontal π s m)
    (totalFamily_weight π s m) hr

end OppositeBasis
end Langlands.RealReductive.Zuckerman
