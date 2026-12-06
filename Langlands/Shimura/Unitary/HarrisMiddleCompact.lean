import Langlands.Representation.Archimedean.HarishChandraFiniteQuotient
import Langlands.Representation.Archimedean.UnitaryFirstBlock
import Langlands.Shimura.Unitary.HarrisPositiveCompactBlock

/-! # The middle compact block of the Harris Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.UnitaryFirstBlock Algebra.RankOneMatrix
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] (d : I) (r : ℕ)

local notation "D" => Fin (r + 2)
local notation "a" => (0 : D)
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix D D ℂ
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔩" => harrisWittLevi d r
local notation "K" => harrisKInfinity (r + 2) I d
local notation "M" => Matrix.unitaryGroup (Fin r) ℂ
local notation "𝔪" => Matrix (Fin r) (Fin r) ℂ

/-- The two Witt lines carry the same scalar, with the smaller matrix
on the middle coordinates. -/
def harrisMiddleBlock (A : 𝔪) (z : ℂ) : Mat :=
  harrisPositiveBlock r (firstBlock A z) z

private theorem harrisMiddleBlock_left_row (A : 𝔪) (z : ℂ) (i : D) :
    harrisMiddleBlock r A z a i = if i = a then z else 0 := by
  have h0 : a = (0 : Fin (r + 1)).castSucc := rfl
  induction i using Fin.lastCases with
  | last =>
    rw [ite_eq_right (harrisWitt_indices_ne r).symm, harrisMiddleBlock, h0,
      harrisPositiveBlock_castSucc_last]
  | cast i =>
    rw [harrisMiddleBlock, h0, harrisPositiveBlock_castSucc]
    induction i using Fin.cases <;> simp

private theorem harrisMiddleBlock_right_row (A : 𝔪) (z : ℂ) (i : D) :
    harrisMiddleBlock r A z b i = if i = b then z else 0 := by
  induction i using Fin.lastCases <;> simp [harrisMiddleBlock, Fin.castSucc_ne_last]

private theorem harrisMiddleBlock_left_col (A : 𝔪) (z : ℂ) (i : D) :
    harrisMiddleBlock r A z i a = if i = a then z else 0 := by
  have h0 : a = (0 : Fin (r + 1)).castSucc := rfl
  induction i using Fin.lastCases with
  | last =>
    rw [ite_eq_right (harrisWitt_indices_ne r).symm, harrisMiddleBlock, h0,
      harrisPositiveBlock_last_castSucc]
  | cast i =>
    rw [harrisMiddleBlock, h0, harrisPositiveBlock_castSucc]
    induction i using Fin.cases <;> simp

private theorem harrisMiddleBlock_right_col (A : 𝔪) (z : ℂ) (i : D) :
    harrisMiddleBlock r A z i b = if i = b then z else 0 := by
  induction i using Fin.lastCases <;> simp [harrisMiddleBlock, Fin.castSucc_ne_last]

@[simp] theorem harrisMiddleBlock_middle (A : 𝔪) (z : ℂ) (i j : Fin r) :
    harrisMiddleBlock r A z i.succ.castSucc j.succ.castSucc = A i j := by
  rw [harrisMiddleBlock, harrisPositiveBlock_castSucc, firstBlock_succ_succ]

theorem wittConjugation_harrisMiddleBlock (A : 𝔪) (z : ℂ) :
    wittConjugation (harrisWitt_indices_ne r) (harrisMiddleBlock r A z) =
      harrisMiddleBlock r A z := by
  let B := wittBasis (harrisWitt_indices_ne r)
  let Z := harrisMiddleBlock r A z
  have hl (v : D → ℂ) : (Z *ᵥ v) a = z * v a := by
    simp [Matrix.mulVec, dotProduct, Z, harrisMiddleBlock_left_row, ite_mul]
  have hr (v : D → ℂ) : (Z *ᵥ v) b = z * v b := by
    simp [Matrix.mulVec, dotProduct, Z, harrisMiddleBlock_right_row, ite_mul]
  have hBa (v : D → ℂ) : B v a = v a + v b := by simp [B, wittBasis]
  have hBb (v : D → ℂ) : B v b = v a - v b := by
    simp [B, wittBasis, (harrisWitt_indices_ne r).symm]
  have hB (w : D → ℂ) (j : D) (hja : j ≠ a) (hjb : j ≠ b) : B w j = w j := by
    simp [B, wittBasis, hja, hjb]
  have hc (v : D → ℂ) : B (Z *ᵥ v) = Z *ᵥ B v := by
    funext i
    by_cases hi : i = a
    · subst i
      rw [hl, hBa, hBa, hl, hr, mul_add]
    by_cases hj : i = b
    · subst i
      rw [hr, hBb, hBb, hl, hr, mul_sub]
    rw [hB _ i hi hj, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hja : j = a
    · subst j
      simp [Z, harrisMiddleBlock_left_col, hi]
    by_cases hjb : j = b
    · subst j
      simp [Z, harrisMiddleBlock_right_col, hj]
    rw [hB v j hja hjb]
  change wittConjugation (harrisWitt_indices_ne r) Z = Z
  apply Matrix.toLinAlgEquiv'.injective
  apply LinearMap.ext
  intro v
  simp only [wittConjugation, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
    LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, Matrix.toLinAlgEquiv'_apply]
  change B (Z *ᵥ B.symm v) = Z *ᵥ v
  rw [hc, LinearEquiv.apply_symm_apply]

/-- The embedded `U(r)` in the Harris compact group fixes the two Witt
lines pointwise. -/
def harrisMiddleCompact : (M) →* K :=
  (harrisPositiveCompact d r).comp firstUnitary

theorem continuous_harrisMiddleCompact : Continuous (harrisMiddleCompact d r) :=
  (continuous_harrisPositiveCompact d r).comp continuous_firstUnitary

private abbrev middleLieInclusion : (𝔪) →ₗ⁅ℂ⁆ 𝔤 :=
  (harrisPositiveCompactLie d r).comp firstBlockLie

theorem harrisWittProjection_middleLieInclusion (X : 𝔪) :
    harrisWittProjection d r (middleLieInclusion d r X) = harrisMiddleBlock r X 0 := by
  change (wittConjugation (harrisWitt_indices_ne r)).symm
    ((harrisPositiveCompactLie d r (firstBlockLie X)).matrices d) = _
  rw [harrisPositiveCompactLie_matrices, Pi.single_eq_same]
  exact (AlgEquiv.symm_apply_eq _).mpr (wittConjugation_harrisMiddleBlock r X 0).symm

private theorem middleLieInclusion_mem_levi (X : 𝔪) :
    middleLieInclusion d r X ∈ 𝔩 := by
  rw [mem_harrisWittLevi, harrisWittProjection_middleLieInclusion]
  intro i j hij
  by_cases hi : i = a
  · subst i
    simp [harrisMiddleBlock_left_row]
  by_cases hb₁ : i = b
  · subst i
    simp [harrisMiddleBlock_right_row]
  by_cases hj : j = a
  · subst j
    simp [harrisMiddleBlock_left_col]
  by_cases hb₂ : j = b
  · subst j
    simp [harrisMiddleBlock_right_col]
  exact (hij (by simp [weight, hi, hb₁, hj, hb₂])).elim

/-- The differential of the middle compact block, valued in the Levi. -/
def harrisMiddleLie : (𝔪) →ₗ⁅ℂ⁆ (𝔩) where
  toFun X := ⟨middleLieInclusion d r X, middleLieInclusion_mem_levi d r X⟩
  map_add' X Y := Subtype.ext (map_add (middleLieInclusion d r) X Y)
  map_smul' c X := Subtype.ext (map_smul (middleLieInclusion d r) c X)
  map_lie' {X Y} := Subtype.ext ((middleLieInclusion d r).map_lie X Y)

@[simp] theorem harrisWittProjection_harrisMiddleLie (X : 𝔪) :
    harrisWittProjection d r (harrisMiddleLie d r X) = harrisMiddleBlock r X 0 :=
  harrisWittProjection_middleLieInclusion d r X

theorem isTangent_harrisMiddleCompact (γ : ℝ → M) (X : 𝔪) (hγ : γ 0 = 1)
    (hX : ∀ i j, HasDerivAt (fun t => (γ t : 𝔪) i j) (X i j) 0) :
    (harrisPair (r + 2) I d).IsTangent (fun t => harrisMiddleCompact d r (γ t))
      (harrisMiddleLie d r X) := by
  exact isHarrisTangent_harrisPositiveCompact d r (fun t => firstUnitary (γ t))
    (firstBlockLie X) (by rw [hγ, map_one]) (hasDerivAt_firstUnitary γ X hX)

private theorem exists_middleCompact_curve (k : M) :
    ∃ (γ : ℝ → M) (X : 𝔪), γ 0 = 1 ∧ γ 1 = k ∧
      (∀ s t, γ (s + t) = γ s * γ t) ∧
      (∀ i j, HasDerivAt (fun t => (γ t : 𝔪) i j) (X i j) 0) := by
  obtain ⟨X, hX, rfl⟩ := ComplexSphericalLieGroup.exists_skewExp_eq k
  refine ⟨fun t => skewExp (t • X) (star_real_smul_of_skew hX t), X, skewExp_zero_smul hX, ?_,
    skewExp_add_smul hX, hasDerivAt_skewExp_entry hX⟩
  apply Subtype.ext
  simp

variable {V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {ρ : Representation ℂ (harrisKInfinity (r + 2) I d) V}
  {π : HarrisLieAlgebra (r + 2) I →ₗ⁅ℂ⁆ Module.End ℂ V}
  {σ : harrisWittLevi d r →ₗ⁅ℂ⁆ Module.End ℂ E}

variable (hρ : (harrisPair (r + 2) I d).IsGKModule (V := V) ρ π) (q : V →ₗ[ℂ] E)
  (hq : ∀ X : harrisWittLevi d r, ∀ v, q (π X v) = σ X (q v))

include hρ hq in
private theorem harrisMiddleCompact_preserves_ker (k : M) (v : V) (hv : q v = 0) :
    q (ρ (harrisMiddleCompact d r k) v) = 0 := by
  obtain ⟨γ, X, hγ0, rfl, hγadd, hX⟩ := exists_middleCompact_curve r k
  let G (t : ℝ) : K := harrisMiddleCompact d r (γ t)
  have hG0 : G 0 = 1 := (congrArg (harrisMiddleCompact d r) hγ0).trans (map_one _)
  have hGadd (s t : ℝ) : G (s + t) = G s * G t :=
    (congrArg (harrisMiddleCompact d r) (hγadd s t)).trans (map_mul _ _ _)
  have ht := isTangent_harrisMiddleCompact d r γ X hγ0 hX
  exact map_representation_curve_eq_zero ρ G hG0 hGadd
    (π (harrisMiddleLie d r X)) (σ (harrisMiddleLie d r X)) q (hρ.2.2.1 _ _ ht)
    (hq (harrisMiddleLie d r X)) v hv 1

/-- A finite-dimensional Levi quotient that is realised in a Harris pair
module inherits an action of the middle compact group. -/
def harrisMiddleQuotient (hs : Function.Surjective q) : Representation ℂ M E :=
  representationOfSurjective (ρ.comp (harrisMiddleCompact d r)) q hs
    (harrisMiddleCompact_preserves_ker d r hρ q hq)

@[simp] theorem harrisMiddleQuotient_apply (hs : Function.Surjective q) (k : M) (v : V) :
    harrisMiddleQuotient d r hρ q hq hs k (q v) = q (ρ (harrisMiddleCompact d r k) v) :=
  representationOfSurjective_apply _ _ _ _ _ _

theorem continuous_coefficient_harrisMiddleQuotient (hs : Function.Surjective q)
    (v : E) (ℓ : E →ₗ[ℂ] ℂ) :
    Continuous fun k => ℓ (harrisMiddleQuotient d r hρ q hq hs k v) := by
  obtain ⟨w, rfl⟩ := hs v
  simp_rw [harrisMiddleQuotient_apply]
  exact (hρ.2.1 w (ℓ.comp q)).comp (continuous_harrisMiddleCompact d r)

theorem hasDerivAt_coefficient_harrisMiddleQuotient (hs : Function.Surjective q)
    (γ : ℝ → M) (X : 𝔪) (hγ : γ 0 = 1)
    (hX : ∀ i j, HasDerivAt (fun t => (γ t : 𝔪) i j) (X i j) 0)
    (v : E) (ℓ : E →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (harrisMiddleQuotient d r hρ q hq hs (γ t) v))
      (ℓ (σ (harrisMiddleLie d r X) v)) 0 := by
  obtain ⟨w, rfl⟩ := hs v
  simpa only [harrisMiddleQuotient_apply, LinearMap.comp_apply, hq] using
    hρ.2.2.1 _ _ (isTangent_harrisMiddleCompact d r γ X hγ hX) w (ℓ.comp q)

include hρ hq in
/-- A Levi intertwiner to a finite-dimensional representation differentiating
to the prescribed middle Lie action also intertwines the middle compact actions. -/
theorem harrisMiddleCompact_intertwines (τ : Representation ℂ M E)
    (hτ : ∀ (γ : ℝ → M) (X : 𝔪), γ 0 = 1 →
      (∀ i j, HasDerivAt (fun t => (γ t : 𝔪) i j) (X i j) 0) →
      ∀ (v : E) (ℓ : E →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (τ (γ t) v)) (ℓ (σ (harrisMiddleLie d r X) v)) 0)
    (k : M) (v : V) : q (ρ (harrisMiddleCompact d r k) v) = τ k (q v) := by
  obtain ⟨γ, X, hγ0, rfl, hγadd, hX⟩ := exists_middleCompact_curve r k
  let G (t : ℝ) : K := harrisMiddleCompact d r (γ t)
  have hGadd (s t : ℝ) : G (s + t) = G s * G t :=
    (congrArg (harrisMiddleCompact d r) (hγadd s t)).trans (map_mul _ _ _)
  have ht := isTangent_harrisMiddleCompact d r γ X hγ0 hX
  let A := σ (harrisMiddleLie d r X)
  let f (t : ℝ) := q (ρ (G t) v) - τ (γ t) (q v)
  apply sub_eq_zero.mp
  apply eq_zero_of_linear_coefficient_ode A f
  · intro t ℓ
    have h₁ := hasDerivAt_coefficient_of_additive_curve ρ G hGadd
      (π (harrisMiddleLie d r X)) (hρ.2.2.1 _ _ ht) v (ℓ.comp q) t
    have h₂ := hasDerivAt_coefficient_of_additive_curve τ γ hγadd A
      (hτ γ X hγ0 hX) (q v) ℓ t
    simpa only [f, map_sub, LinearMap.comp_apply, hq, A] using h₁.fun_sub h₂
  · simp [f, G, hγ0]

end Langlands.Shimura
