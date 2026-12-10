import Langlands.Representation.Archimedean.CoverOppositeKernelUniformBound

/-!
# Approximate identity from the compact split kernel

Dividing by the nonzero scalar of the compact Schur average gives an
approximate identity. A preliminary determinant localization lets the
uniform operator bound and the first derivative estimate use the same seed.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Set Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {σ : P.coverM p →* (V →L[ℂ] V)} {ν : P.ComplexDual}
  [LocallyCompactSpace (P.coverContractingParabolic p)]
  [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure (R.coverMaximalCompact p))
  [IsHaarMeasure μ] [Measure.IsMulRightInvariant μ]
  [MeasurableSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [BorelSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  (η : Measure ((P.coverM p).comap (R.coverMaximalCompact p).subtype))
  [IsProbabilityMeasure η] [Measure.IsMulLeftInvariant η] [Measure.IsMulRightInvariant η]

local notation "K" => R.coverMaximalCompact p
local notation "mass" => P.coverOppositePowerMass p hp hP μ
local notation "b" => P.coverOppositeKernelScalar p hp hP μ
local notation "loc" => coverLocalizedCompactSection p P hp
local notation "ιM" => Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP)
local notation "γ" => R.compactOneParameter p

/-- The compact split kernel divided by its leading scalar. -/
def coverSplitApproximateIdentity [CompactSpace K] (F : P.inducedSmooth p σ ν)
    (seed : C(K, V)) (N : ℕ) (s : ℝ) : C(K, V) →L[ℂ] C(K, V) :=
  (b ν seed N)⁻¹ • P.coverNormalizedSplitKernelOperator p hp hP μ F (seed 1) N s

variable [FiniteDimensional ℂ V]
  (hσc : IsContinuousRepresentation σ) (hσ : ∀ (m : P.coverM p) (v : V), ‖σ m v‖ = ‖v‖)
  (hirr : IsTopologicallyIrreducible σ)

include η hσc hσ hirr in
/-- A common localized seed with a determinant power at least `Nmin` gives
a uniformly bounded family of approximate identities with an exponentially
small error controlled by first derivatives. -/
theorem exists_coverSplitApproximateIdentity_bounds_with_lower_bound [CompactSpace K]
    (hr : P.IsAmbientRegular) {Q : Set P.ComplexDual} (hQ : IsCompact Q)
    (seed : C(K, V)) (hseed : seed 1 ≠ 0) (Nmin : ℕ) :
    ∃ J N : ℕ, Nmin ≤ N ∧ N ≠ 0 ∧ 0 < mass N ∧
      ∃ (d : ℕ) (X : Fin d → R.realKAlgebra), ∃ D ≥ (0 : ℝ), ∃ A ≥ (0 : ℝ),
        ∃ B ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∃ β > (0 : ℝ),
        ∀ (ν : P.ComplexDual), ν ∈ Q →
          β ≤ ‖P.coverOppositeKernelScalar p hp hP μ ν (loc seed J) N‖ ∧
          ∀ s ≥ (0 : ℝ), ∀ (F : P.inducedSmooth p σ ν),
            (∀ k : K, F.val (k : E) = loc seed (J + N) k) →
            ‖P.coverSplitApproximateIdentity p hp hP μ F (loc seed J) N s‖ ≤ B ∧
            ∀ (u : C(K, V)) (hu : IsSmoothAlong γ u),
              (∀ (k : K) (m : P.coverM p), u (k * ιM m) = σ m⁻¹ (u k)) →
              ‖P.coverSplitApproximateIdentity p hp hP μ F (loc seed J) N s u - u‖ ≤
                A * Real.exp (-s * δ) * (‖u‖ + D * ∑ j, ‖R.coverCompactRightDerivative p u hu (X j)‖) := by
  obtain ⟨J, L, hL, hUniform⟩ :=
    P.exists_coverNormalizedSplitSectionL1_le p hp hP μ η hσ hr hQ seed
  let seed₀ := loc seed J
  have hseed₀ : seed₀ 1 ≠ 0 := by simpa only [seed₀, coverLocalizedCompactSection_one] using hseed
  obtain ⟨N, hmin, hN, hMass, d, X, D, hD, A, hA, δ, hδ, β, hβ, hError⟩ :=
    P.exists_coverNormalizedSplitKernel_sub_le_with_lower_bound
      p hp hP μ η hσc hσ hirr hr hQ seed₀ hseed₀ Nmin
  let L₀ := ‖seed₀ 1‖ * L / mass N
  have hL₀ : 0 ≤ L₀ := div_nonneg (mul_nonneg (norm_nonneg _) hL) hMass.le
  refine ⟨J, N, hmin, hN, hMass, d, X, D, hD, β⁻¹ * A, by positivity, β⁻¹ * L₀, by positivity,
    δ, hδ, β, hβ, fun ν hν => ⟨(hError ν hν).1, ?_⟩⟩
  intro s hs F hF
  have hTotal : J + N ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hN) (Nat.le_add_left _ _))
  have hI := hUniform (J + N) (Nat.le_add_right _ _) hTotal ν hν s hs F hF
  let T := P.coverNormalizedSplitKernelOperator p hp hP μ F (seed₀ 1) N s
  let z := b ν seed₀ N
  have hz : β ≤ ‖z‖ := (hError ν hν).1
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (hβ.trans_le hz)
  have hzinv : ‖z⁻¹‖ ≤ β⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hβ hz
  have hnormT : ‖T‖ ≤ L₀ :=
    (P.norm_coverNormalizedSplitKernelOperator_le p hp hP μ F (seed₀ 1) N s hMass).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI (norm_nonneg _)) hMass.le)
  refine ⟨?_, ?_⟩
  · change ‖z⁻¹ • T‖ ≤ β⁻¹ * L₀
    apply (ContinuousLinearMap.opNorm_smul_le z⁻¹ T).trans
    exact mul_le_mul hzinv hnormT (norm_nonneg T) (by positivity)
  have hF₀ (k : K) : F.val (k : E) = loc seed₀ N k := by
    simp only [hF, seed₀, coverLocalizedCompactSection_apply, smul_smul, pow_add, mul_comm]
  intro u hu hCov
  have hR := (hError ν hν).2 s hs F u hu hF₀ hCov
  have he : z⁻¹ • T u - u = z⁻¹ • (T u - z • u) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hz₀, one_smul]
  change ‖z⁻¹ • T u - u‖ ≤ _
  rw [he, norm_smul]
  calc
    _ ≤ β⁻¹ * (A * Real.exp (-s * δ) *
        (‖u‖ + D * ∑ j, ‖R.coverCompactRightDerivative p u hu (X j)‖)) :=
      mul_le_mul hzinv hR (norm_nonneg _) (by positivity)
    _ = _ := by ring

include η hσc hσ hirr in
/-- Uniform operator norm and first-derivative error for split approximate identities. -/
theorem exists_coverSplitApproximateIdentity_bounds [CompactSpace K]
    (hr : P.IsAmbientRegular) {Q : Set P.ComplexDual} (hQ : IsCompact Q)
    (seed : C(K, V)) (hseed : seed 1 ≠ 0) :
    ∃ J N : ℕ, N ≠ 0 ∧ 0 < mass N ∧
      ∃ (d : ℕ) (X : Fin d → R.realKAlgebra), ∃ D ≥ (0 : ℝ), ∃ A ≥ (0 : ℝ),
        ∃ B ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∃ β > (0 : ℝ),
        ∀ (ν : P.ComplexDual), ν ∈ Q →
          β ≤ ‖P.coverOppositeKernelScalar p hp hP μ ν (loc seed J) N‖ ∧
          ∀ s ≥ (0 : ℝ), ∀ (F : P.inducedSmooth p σ ν),
            (∀ k : K, F.val (k : E) = loc seed (J + N) k) →
            ‖P.coverSplitApproximateIdentity p hp hP μ F (loc seed J) N s‖ ≤ B ∧
            ∀ (u : C(K, V)) (hu : IsSmoothAlong γ u),
              (∀ (k : K) (m : P.coverM p), u (k * ιM m) = σ m⁻¹ (u k)) →
              ‖P.coverSplitApproximateIdentity p hp hP μ F (loc seed J) N s u - u‖ ≤
                A * Real.exp (-s * δ) * (‖u‖ + D * ∑ j, ‖R.coverCompactRightDerivative p u hu (X j)‖) := by
  obtain ⟨J, N, _, hN⟩ :=
    P.exists_coverSplitApproximateIdentity_bounds_with_lower_bound
      p hp hP μ η hσc hσ hirr hr hQ seed hseed 0
  exact ⟨J, N, hN⟩

end Langlands.RealReductive.ParabolicPair
