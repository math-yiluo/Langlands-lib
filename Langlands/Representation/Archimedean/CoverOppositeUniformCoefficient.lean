import Langlands.Representation.Archimedean.CoverOppositeCompactTest
import Langlands.Representation.Archimedean.CoverOppositeVectorMass

/-!
# A uniform normalized coefficient estimate for the lifted opposite chart

First compact derivatives bound the contracting error, and localization
bounds the error from replacing the vector mass by the seed at the identity.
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
  [LocallyCompactSpace (P.coverContractingParabolic p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure (R.coverMaximalCompact p))

local notation "K" => R.coverMaximalCompact p
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "mass" => P.coverOppositePowerMass p hp hP μ

variable [LocallyCompactSpace E] {σ : P.coverM p →* (V →L[ℂ] V)}

variable [T2Space E] [SecondCountableTopology E]
  [IsHaarMeasure μ] [Measure.IsMulRightInvariant μ]
  [MeasurableSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [BorelSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  (η : Measure ((P.coverM p).comap (R.coverMaximalCompact p).subtype))
  [IsProbabilityMeasure η] [Measure.IsMulLeftInvariant η]
  (hσ : ∀ (m : P.coverM p) (w : V), ‖σ m w‖ = ‖w‖)

include η hσ in
/-- On a compact parameter set, choose a single positive determinant power.
The normalized coefficient differs from the identity pairing by a uniformly
small multiple of the test supremum norm plus an exponentially decaying
multiple of its supremum and first derivative norms. -/
theorem exists_coverNormalizedSplitMatrixCoefficient_sub_le
    (hr : P.IsAmbientRegular) {Q : Set P.ComplexDual} (hQ : IsCompact Q)
    (seed : C(K, V)) (ε : ℝ) (hε : 0 < ε) :
    letI : CompactSpace K :=
      isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
    ∃ N : ℕ, N ≠ 0 ∧ 0 < mass N ∧
      ∃ (d : ℕ) (X : Fin d → R.realKAlgebra), ∃ D ≥ (0 : ℝ), ∃ A ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ ν ∈ Q, ∀ (s : ℝ), 0 ≤ s →
          ∀ (F : P.inducedSmooth p σ ν) (v : C(K, V))
            (hv : IsSmoothAlong (R.compactOneParameter p) v),
            (∀ k : K, F.val (k : E) = coverLocalizedCompactSection p P hp seed N k) →
            (∀ (k : K) (u : P.coverM p),
              v (k * Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP) u) =
                σ u⁻¹ (v k)) →
            ‖P.coverNormalizedSplitMatrixCoefficient p hp hP μ F v N s -
              inner ℂ (v 1) (seed 1)‖ ≤
              A * Real.exp (-s * δ) * (‖v‖ + D * ∑ i, ‖R.coverCompactRightDerivative p v hv (X i)‖) +
                ε * ‖v‖ := by
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  obtain ⟨d, X, ρ, hρ, D, hD, htest⟩ :=
    P.exists_norm_coverCompactSection_opposite_sub_le p hp hP (V := V)
  obtain ⟨N, hN, hMass, A, hA, δ, hδ, hEstimate⟩ :=
    P.exists_coverNormalizedSplitMatrixCoefficient_sub_vectorMass_le p hp hP μ η hσ hr hQ
      seed ρ hρ ε hε
  refine ⟨N, hN, hMass, d, X, D, hD, A, hA, δ, hδ, fun ν hν s hs F v hv hF hCov => ?_⟩
  obtain ⟨hnear, hmain⟩ := hEstimate ν hν
  have hErrNonneg : 0 ≤ D * ∑ i, ‖R.coverCompactRightDerivative p v hv (X i)‖ :=
    mul_nonneg hD (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hlead : ‖inner ℂ (v 1) (P.coverOppositeVectorMass p hp hP μ ν seed N) -
      inner ℂ (v 1) (seed 1)‖ ≤ ε * ‖v‖ := by
    rw [← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul (v.norm_coe_le_norm 1) hnear.le
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hmain s hs F v _ hErrNonneg hF hCov (htest v hv)) hlead)

end Langlands.RealReductive.ParabolicPair
