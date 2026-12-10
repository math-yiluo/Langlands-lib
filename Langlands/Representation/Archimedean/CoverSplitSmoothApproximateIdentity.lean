import Langlands.Representation.Archimedean.CoverCompactSmoothOperator
import Langlands.Representation.Archimedean.CoverSplitApproximateIdentity

/-!
# The split approximate identity on smooth compact sections

The split kernel preserves the smooth compact sections. The left derivative
seminorms satisfy uniform operator bounds and exponential error bounds.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Set Langlands.Archimedean Langlands.LinearLieGroup Langlands.Analysis
  MeasureTheory MeasureTheory.Measure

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
  [IsHaarMeasure μ]
  [MeasurableSpace (P.CoverCompactQuotient p)] [MeasurableSpace P.oppositePair.nilradicalLieSpace]
  [CompactSpace (R.coverMaximalCompact p)]

local notation "K" => R.coverMaximalCompact p
local notation "S" => P.compactSmooth p σ
local notation "ι" => P.compactSmoothToContinuousMap p σ
local notation "ιM" => Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP)
local notation "L" => P.compactSmoothLeftWord p σ hp
local notation "mass" => P.coverOppositePowerMass p hp hP μ
local notation "b₀" => P.coverOppositeKernelScalar p hp hP μ
local notation "loc" => coverLocalizedCompactSection p P hp

omit [CompleteSpace V] in
private theorem coverSplitApproximateIdentity_leftTranslate (F : P.inducedSmooth p σ ν)
    (seed : C(K, V)) (N : ℕ) (s : ℝ) (r : K) (u : C(K, V)) :
    P.coverSplitApproximateIdentity p hp hP μ F seed N s (compactLeftTranslate r u) =
      compactLeftTranslate r (P.coverSplitApproximateIdentity p hp hP μ F seed N s u) := by
  ext x
  simp only [coverSplitApproximateIdentity, _root_.smul_apply, ContinuousMap.smul_apply,
    compactLeftTranslate_apply, coverNormalizedSplitKernelOperator_apply]
  exact congrArg (fun z : V => (b₀ ν seed N)⁻¹ • z)
    (P.coverNormalizedSplitKernel_comp_mul_left p hp hP μ F (seed 1) N s u r x)

variable [Measure.IsMulRightInvariant μ]

private theorem coverSplitApproximateIdentity_mem (F : P.inducedSmooth p σ ν)
    (seed : C(K, V)) (N : ℕ) (s : ℝ) (u : S) :
    ((P.coverSplitApproximateIdentity p hp hP μ F seed N s (ι u) : C(K, V)) : K → V) ∈ S := by
  let T := P.coverSplitApproximateIdentity p hp hP μ F seed N s
  refine ⟨(R.coverCompactLeftWordDerivative_map p hp (T.restrictScalars ℝ)
    (P.coverSplitApproximateIdentity_leftTranslate p hp hP μ F seed N s) (ι u) u.property.1).1, ?_⟩
  intro k m hk hm
  let mM : P.coverM p := ⟨m, hm⟩
  have he : ιM mM = (⟨m, hk⟩ : K) := Subtype.ext rfl
  change T (ι u) (k * (⟨m, hk⟩ : K)) = σ mM⁻¹ (T (ι u) k)
  rw [← he]
  simp only [T, coverSplitApproximateIdentity, _root_.smul_apply,
    ContinuousMap.smul_apply, coverNormalizedSplitKernelOperator_apply, map_smul]
  exact congrArg (fun z : V => (b₀ ν seed N)⁻¹ • z)
    (P.coverNormalizedSplitKernel_mul_coverM p hp hP μ F (seed 1) N s (ι u) k mM)

/-- The split approximate identity restricted to smooth compact sections. -/
def coverSplitSmoothApproximateIdentity (F : P.inducedSmooth p σ ν)
    (seed : C(K, V)) (N : ℕ) (s : ℝ) : S →ₗ[ℂ] S :=
  P.compactSmoothOperator p σ (P.coverSplitApproximateIdentity p hp hP μ F seed N s)
    (P.coverSplitApproximateIdentity_mem p hp hP μ F seed N s)

@[simp] theorem compactSmoothToContinuousMap_coverSplitSmoothApproximateIdentity
    (F : P.inducedSmooth p σ ν) (seed : C(K, V)) (N : ℕ) (s : ℝ) (u : S) :
    ι (P.coverSplitSmoothApproximateIdentity p hp hP μ F seed N s u) =
      P.coverSplitApproximateIdentity p hp hP μ F seed N s (ι u) :=
  P.compactSmoothToContinuousMap_operator p σ _ _ u

theorem compactSmoothLeftWord_coverSplitSmoothApproximateIdentity
    (F : P.inducedSmooth p σ ν) (seed : C(K, V)) (N : ℕ) (s : ℝ)
    (w : List R.realKAlgebra) (u : S) :
    L w (P.coverSplitSmoothApproximateIdentity p hp hP μ F seed N s u) =
      P.coverSplitApproximateIdentity p hp hP μ F seed N s (L w u) :=
  P.compactSmoothLeftWord_operator p σ hp _ _
    (P.coverSplitApproximateIdentity_leftTranslate p hp hP μ F seed N s) w u

variable [FiniteDimensional ℂ V]
  [BorelSpace (P.CoverCompactQuotient p)] [BorelSpace P.oppositePair.nilradicalLieSpace]
  [MeasurableSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [BorelSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  (η : Measure ((P.coverM p).comap (R.coverMaximalCompact p).subtype))
  [IsProbabilityMeasure η] [Measure.IsMulLeftInvariant η] [Measure.IsMulRightInvariant η]
  (hσc : IsContinuousRepresentation σ) (hσ : ∀ (m : P.coverM p) (v : V), ‖σ m v‖ = ‖v‖)
  (hirr : IsTopologicallyIrreducible σ)
  {d : ℕ} (b : Module.Basis (Fin d) ℝ R.realKAlgebra)

local notation "q" => P.compactSmoothLeftSeminorm p σ hp b
local notation "split" => P.coverSplitSmoothApproximateIdentity p hp hP μ

include η hσc hσ hirr in
/-- On a compact parameter set, a localization power at least `Nmin` gives
uniform bounds for the split approximate identity in every compact left
seminorm. The error decays exponentially in `s` and uses the next seminorm
of the input. -/
theorem exists_coverSplitSmoothApproximateIdentity_bounds_with_lower_bound
    (hr : P.IsAmbientRegular) {Q : Set P.ComplexDual} (hQ : IsCompact Q)
    (seed : C(K, V)) (hseed : seed 1 ≠ 0) (Nmin : ℕ) :
    ∃ J N : ℕ, Nmin ≤ N ∧ N ≠ 0 ∧ 0 < mass N ∧
      ∃ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∃ β > (0 : ℝ),
        ∀ (ν : P.ComplexDual), ν ∈ Q →
          β ≤ ‖b₀ ν (loc seed J) N‖ ∧
          ∀ s ≥ (0 : ℝ), ∀ (F : P.inducedSmooth p σ ν),
            (∀ k : K, F.val (k : E) = loc seed (J + N) k) →
            ∀ m u, q m (split F (loc seed J) N s u) ≤ B * q m u ∧
              q m (split F (loc seed J) N s u - u) ≤ C * Real.exp (-s * δ) * q (m + 1) u := by
  obtain ⟨J, N, hmin, hN, hMass, j, X, D, hD, A, hA, B, hB, δ, hδ, β, hβ, hb⟩ :=
    P.exists_coverSplitApproximateIdentity_bounds_with_lower_bound
      p hp hP μ η hσc hσ hirr hr hQ seed hseed Nmin
  obtain ⟨C, hC, hTransfer⟩ :=
    P.exists_compactSmoothLeftSeminorm_error_le p σ hp b X hD
  refine ⟨J, N, hmin, hN, hMass, B, hB, C * A, mul_nonneg hC hA, δ, hδ, β, hβ, ?_⟩
  intro ν hν
  refine ⟨(hb ν hν).1, ?_⟩
  intro s hs F hF m u
  obtain ⟨hNorm, hErr⟩ := (hb ν hν).2 s hs F hF
  let T := P.coverSplitApproximateIdentity p hp hP μ F (loc seed J) N s
  let U := split F (loc seed J) N s
  have hU (w : List R.realKAlgebra) (v : S) : L w (U v) = T (L w v) :=
    P.compactSmoothLeftWord_coverSplitSmoothApproximateIdentity p hp hP μ F (loc seed J) N s w v
  refine ⟨P.compactSmoothLeftSeminorm_operator_le p σ hp b T U hU hNorm m u, ?_⟩
  rw [mul_assoc C A (Real.exp (-s * δ))]
  apply hTransfer T U hU (mul_nonneg hA (Real.exp_pos _).le) _ m u
  intro v hv
  exact hErr v hv.1 fun k z => hv.2 k z (ιM z).property z.property

include η hσc hσ hirr in
/-- Uniform split approximate identity estimates in all compact left seminorms. -/
theorem exists_coverSplitSmoothApproximateIdentity_bounds
    (hr : P.IsAmbientRegular) {Q : Set P.ComplexDual} (hQ : IsCompact Q)
    (seed : C(K, V)) (hseed : seed 1 ≠ 0) :
    ∃ J N : ℕ, N ≠ 0 ∧ 0 < mass N ∧
      ∃ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∃ β > (0 : ℝ),
        ∀ (ν : P.ComplexDual), ν ∈ Q →
          β ≤ ‖b₀ ν (loc seed J) N‖ ∧
          ∀ s ≥ (0 : ℝ), ∀ (F : P.inducedSmooth p σ ν),
            (∀ k : K, F.val (k : E) = loc seed (J + N) k) →
            ∀ m u, q m (split F (loc seed J) N s u) ≤ B * q m u ∧
              q m (split F (loc seed J) N s u - u) ≤ C * Real.exp (-s * δ) * q (m + 1) u := by
  obtain ⟨J, N, _, hN⟩ :=
    P.exists_coverSplitSmoothApproximateIdentity_bounds_with_lower_bound
      p hp hP μ η hσc hσ hirr b hr hQ seed hseed 0
  exact ⟨J, N, hN⟩

end Langlands.RealReductive.ParabolicPair
