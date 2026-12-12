import Langlands.Representation.RealReductive.MinimalChamberWeights
import Langlands.Representation.RealReductive.CartanXiSquareIntegrability
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic

/-! # Rapid decay from the strict inequalities on leading exponents -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

open RealReductiveGroup HarishChandraSchwartz
open scoped ENNReal
open private exists_pow_mul_exp_neg_bound from
  Langlands.Representation.RealReductive.CartanXiSquareIntegrability

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

private theorem nonpos_on_center (hn : P.positiveRoots.Nonempty)
    (φ : Module.Dual ℝ P.splitPart)
    (hφ : ∀ H ∈ P.closedPositiveChamber, (∃ α ∈ P.positiveRoots, 0 < α H) → φ H < 0)
    {Z : P.splitPart} (hZ : Z ∈ P.centralSplitRange) : φ Z ≤ 0 := by
  obtain ⟨X, rfl⟩ := hZ
  by_contra! h
  let t := -φ P.regularElement / φ (P.centralSplitInclusion X)
  have hp (α : Module.Dual ℝ P.splitPart) (hα : α ∈ P.positiveRoots) :
      0 < α (P.regularElement + t • P.centralSplitInclusion X) := by
    rw [map_add, map_smul, ParabolicPair.IsRoot.apply_centralSplitInclusion P hα.1,
      smul_zero, add_zero]
    exact hα.2
  obtain ⟨α, hα⟩ := hn
  have he := hφ _ (fun β hβ => (hp β hβ).le) ⟨α, hα, hp α hα⟩
  rw [map_add, map_smul, smul_eq_mul, show t * φ (P.centralSplitInclusion X) =
    -φ P.regularElement from div_mul_cancel₀ _ h.ne', add_neg_cancel] at he
  exact lt_irrefl _ he

open scoped Classical in
private theorem bound_by_simple_rays (hn : P.positiveRoots.Nonempty)
    (T : P.simpleRestrictedRoots → P.splitPart)
    (hT : ∀ i, P.simpleRootEvaluation (T i) = Pi.single i (1 : ℝ))
    (φ : Module.Dual ℝ P.splitPart)
    (hφ : ∀ H ∈ P.closedPositiveChamber, (∃ α ∈ P.positiveRoots, 0 < α H) → φ H < 0)
    {ε : ℝ} (hε : ∀ i, φ (T i) ≤ -ε) {H : P.splitPart} (hH : H ∈ P.closedPositiveChamber) :
    φ H ≤ -ε * P.simpleRootSum H := by
  classical
  let c := P.simpleRootEvaluation H
  let Y := ∑ i, c i • T i
  have he : P.simpleRootEvaluation Y = c := by
    unfold Y
    simp only [map_sum, map_smul, hT, ← Pi.single_smul', smul_eq_mul, mul_one,
      Finset.univ_sum_single]
  have hz : H - Y ∈ P.centralSplitRange := by
    rw [← P.ker_simpleRootEvaluation, LinearMap.mem_ker, map_sub, he]
    exact sub_self _
  have hle := nonpos_on_center hn φ hφ hz
  rw [map_sub] at hle
  refine (sub_nonpos.mp hle).trans ?_
  rw [ParabolicPair.simpleRootSum, LinearMap.sum_apply, Finset.mul_sum]
  unfold Y
  rw [map_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hε i) (hH _ i.property.1)

/-- The strict noncentral inequalities give one common linear upper bound
for a finite set of exponents on the closed chamber with positive roots. -/
theorem exists_simpleRootSum_gap (hP : P.IsMinimal) (hn : P.positiveRoots.Nonempty)
    {S : Set P.ComplexDual} (hS : S.Finite)
    (hneg : ∀ ν ∈ S, ∀ H ∈ P.closedPositiveChamber,
      (∃ α ∈ P.positiveRoots, 0 < α H) → (ν H).re < 0) :
    ∃ ε > 0, ∀ ν ∈ S, ∀ H ∈ P.closedPositiveChamber,
      (ν H).re ≤ -ε * P.simpleRootSum H := by
  classical
  choose T hT using fun i : P.simpleRestrictedRoots =>
    P.simpleRootEvaluation_surjective hP (Pi.single i (1 : ℝ))
  have hray (i : P.simpleRestrictedRoots) : T i ∈ P.closedPositiveChamber := by
    apply P.mem_closedPositiveChamber_iff_simpleRestrictedRoots.mpr
    intro j
    rw [← P.simpleRootEvaluation_apply, hT, Pi.single_apply]
    split <;> norm_num
  have hpos (i : P.simpleRestrictedRoots) : 0 < (i : Module.Dual ℝ P.splitPart) (T i) := by
    rw [← P.simpleRootEvaluation_apply, hT, Pi.single_eq_same]
    exact zero_lt_one
  let pairs := hS.toFinset ×ˢ (Finset.univ : Finset P.simpleRestrictedRoots)
  let value := fun p : P.ComplexDual × P.simpleRestrictedRoots => (p.1 (T p.2)).re
  have hb : ∃ ε > 0, ∀ p ∈ pairs, value p ≤ -ε := by
    by_cases h : pairs.Nonempty
    · obtain ⟨p, hp, hm⟩ := pairs.exists_max_image value h
      have hv : value p < 0 := hneg p.1 (hS.mem_toFinset.mp (Finset.mem_product.mp hp).1)
        _ (hray p.2) ⟨_, p.2.property.1, hpos p.2⟩
      exact ⟨-value p, neg_pos.mpr hv, fun q hq => by simpa using hm q hq⟩
    · exact ⟨1, zero_lt_one, fun p hp => (h ⟨p, hp⟩).elim⟩
  obtain ⟨ε, hε, hb⟩ := hb
  refine ⟨ε, hε, fun ν hν H hH => ?_⟩
  let φ := Complex.reLm.comp (show P.splitPart →ₗ[ℝ] ℂ from ν)
  exact bound_by_simple_rays hn T hT φ (hneg ν hν) (fun i => hb (ν, i)
    (Finset.mem_product.mpr ⟨hS.mem_toFinset.mpr hν, Finset.mem_univ _⟩)) hH

/-- Strict negativity on all noncentral rays of the closed chamber, in the normalization
where a term has exponential factor `exp (ν - ρ)`. -/
def HasStrictlyNegativeLeadingExponents {X : Type*} (E : CoefficientExpansion P X) : Prop :=
  ∀ ν ∈ E.leadingExponents, ∀ H ∈ P.closedPositiveChamber,
    (∃ α ∈ P.positiveRoots, 0 < α H) → (ν H).re < 0

variable {E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact)} {f : G → ℂ}

private theorem exists_zeroChamber_bound (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hf : ∃ B > 0, ∀ k : R.maximalCompact, ‖f k‖ ≤ B)
    (hfin : E.HasFiniteLeadingExponents) (hg : E.GrowthCriterion f)
    (hneg : E.HasStrictlyNegativeLeadingExponents) :
    ∃ (C ε : ℝ) (N : ℕ), 0 < C ∧ 0 < ε ∧
      ∀ H ∈ P.zeroChamber, ∀ k₁ k₂ : R.maximalCompact,
        ‖f ((k₁ : G) * (P.splitPartExp H : G) * (k₂ : G))‖ ≤
          C * (1 + R.cartanLength (P.splitPartExp H : G)) ^ N *
            Real.exp (-ε * P.simpleRootSum H - P.rho H) := by
  by_cases hn : P.positiveRoots.Nonempty
  · obtain ⟨ε, hε, hgap⟩ := exists_simpleRootSum_gap hP hn hfin.1 hneg
    obtain ⟨C, N, hC, hbound⟩ := (hg ((-ε) • P.simpleRootSum - P.rho)).mp
      (fun ν hν H hH => sub_le_sub (hgap ν hν H hH) le_rfl)
    exact ⟨C, ε, N, hC, hε, fun H hH => hbound H hH.1⟩
  · obtain ⟨B, hB, hK⟩ := hf
    refine ⟨B, 1, 0, hB, zero_lt_one, fun H hH k₁ k₂ => ?_⟩
    have hz : H = 0 := by
      by_contra h
      obtain ⟨i, -⟩ := P.exists_simple_pos_of_mem_zeroChamber hR hH h
      exact hn ⟨_, i.property.1⟩
    subst H
    simpa [P.splitPartExp_zero] using hK (k₁ * k₂)

private theorem weighted_bound {C ε δ L S ρ Ξ a B : ℝ} {N n : ℕ}
    (hC : 0 < C) (hε : 0 < ε) (hL : 0 ≤ L) (hS : δ * L ≤ S)
    (hΞ : Real.exp (-ρ) ≤ Ξ)
    (ha : a ≤ C * (1 + L) ^ N * Real.exp (-ε * S - ρ))
    (hB : (1 + L) ^ (N + n) * Real.exp (-(ε * δ) * L) ≤ B) :
    a * (Ξ⁻¹ * (1 + L) ^ n) ≤ C * B := by
  have hp := (Real.exp_pos _).trans_le hΞ
  have he : Real.exp (-ε * S - ρ) ≤ Real.exp (-(ε * δ) * L) * Ξ := by
    rw [sub_eq_add_neg, Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) hΞ (Real.exp_pos _).le (Real.exp_pos _).le
    rw [neg_mul, neg_mul, mul_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hS hε.le)
  calc
    _ ≤ C * (1 + L) ^ N * (Real.exp (-(ε * δ) * L) * Ξ) * (Ξ⁻¹ * (1 + L) ^ n) :=
      mul_le_mul_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_left he (by positivity)))
        (by positivity)
    _ = C * ((1 + L) ^ (N + n) * Real.exp (-(ε * δ) * L)) := by
      rw [pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hB hC.le

/-- The order-zero Schwartz seminorms on the zero group are finite when the leading
exponents satisfy the strict noncentral inequalities of the square-integrability criterion. -/
theorem nu_lt_top_of_strict_leadingExponents (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hf : ∃ B > 0, ∀ k : R.maximalCompact, ‖f k‖ ≤ B)
    (hfin : E.HasFiniteLeadingExponents) (hg : E.GrowthCriterion f)
    (hneg : E.HasStrictlyNegativeLeadingExponents) (r : ℝ) :
    nu (fun g : R.zeroGroup => sphericalXi (P.minimalIwasawaCoordinates hP) (g : G))
      (fun g : R.zeroGroup => R.cartanLength (g : G)) r (fun g : R.zeroGroup => f g) < ⊤ := by
  let n := ⌈r⌉₊
  refine lt_of_le_of_lt (nu_mono (fun g : R.zeroGroup => R.cartanLength_nonneg (g : G))
    (Nat.le_ceil r) _) ?_
  obtain ⟨C, ε, N, hC, hε, hb⟩ := exists_zeroChamber_bound hR hP hf hfin hg hneg
  obtain ⟨δ, hδ, hS⟩ := P.exists_mul_cartanLength_le_simpleRootSum hR
  obtain ⟨B, -, hB⟩ := exists_pow_mul_exp_neg_bound (N + n) (mul_pos hε hδ)
  unfold nu
  refine lt_of_le_of_lt (iSup_le fun g => ?_) (ENNReal.ofReal_lt_top (r := C * B))
  rw [← ofReal_norm, weight, ← ENNReal.ofReal_mul (norm_nonneg _), Real.rpow_natCast]
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨H, hH, k₁, k₂, he⟩ := P.exists_zeroChamber_decomposition g hP
  let X : R.pSpace := ⟨P.splitLieInclusion H, R.mem_pSpace.mpr (P.dagger_eq H H.property)⟩
  have hL : R.cartanLength (g : G) = R.cartanLength (P.splitPartExp H : G) := by
    rw [he]
    exact R.cartanLength_mul_exp_mul k₁ k₂ X
  change ‖f (g : G)‖ * _ ≤ _
  rw [hL, he, sphericalXi_mul_compact, sphericalXi_compact_mul]
  exact weighted_bound hC hε (R.cartanLength_nonneg _) (hS H hH)
    (P.exp_neg_rho_le_sphericalXi hP hH.1) (hb H hH k₁ k₂) (hB _ (R.cartanLength_nonneg _))

end Langlands.RealReductive.CoefficientExpansion
