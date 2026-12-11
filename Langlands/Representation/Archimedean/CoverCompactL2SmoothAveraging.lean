import Langlands.Representation.Archimedean.CoverCompactL2DerivativeRepresentatives
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Smooth Haar averages in the compact picture

Left invariance transfers the Lie derivatives of a Haar average to its
scalar weight. The resulting family in `L²` has continuous representatives
by the compact parametrix.
-/

noncomputable section

open MeasureTheory Set Additive
open Langlands.Analysis

namespace Langlands.Archimedean

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (μ : Measure K) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]

local notation "H" => Lp V 2 μ
local notation "λ₂" => compactLeftRegular (V := V) μ

omit [T2Space K] [SecondCountableTopology K] [CompleteSpace V] in
/-- A continuous weight times a compact left regular orbit is integrable. -/
theorem integrable_smul_compactLeftRegular (ψ : C(K, ℂ)) (v : H) :
    Integrable (fun k => ψ k • λ₂ k v) μ :=
  (ψ.continuous.smul ((isContinuousRepresentation_compactLeftRegular (V := V) μ).comp
    (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Haar integration of a weighted compact left regular orbit, continuous
and complex linear in the weight and in the orbit vector. -/
def compactLeftRegularAverage : C(K, ℂ) →L[ℂ] H →L[ℂ] H := by
  let A (ψ : C(K, ℂ)) (v : H) := ∫ k, ψ k • λ₂ k v ∂μ
  let L : C(K, ℂ) →ₗ[ℂ] H →ₗ[ℂ] H := LinearMap.mk₂ ℂ A
    (fun ψ φ v => by
      simp only [A, ContinuousMap.add_apply, add_smul,
        integral_add (integrable_smul_compactLeftRegular μ ψ v)
          (integrable_smul_compactLeftRegular μ φ v)])
    (fun c ψ v => by simp only [A, ContinuousMap.smul_apply, smul_eq_mul, mul_smul, integral_smul])
    (fun ψ v w => by
      simp only [A, map_add, smul_add, integral_add (integrable_smul_compactLeftRegular μ ψ v)
        (integrable_smul_compactLeftRegular μ ψ w)])
    (fun c ψ v => by simp only [A, map_smul, smul_comm (ψ _) c, integral_smul])
  refine L.mkContinuous₂ (μ.real univ) (fun ψ v => ?_)
  change ‖A ψ v‖ ≤ _
  rw [mul_assoc, mul_comm (μ.real univ)]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun k => by
    rw [norm_smul, norm_compactLeftRegular]
    exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm k) (norm_nonneg v))

omit [T2Space K] [SecondCountableTopology K] [CompleteSpace V] in
theorem compactLeftRegularAverage_apply (ψ : C(K, ℂ)) (v : H) :
    compactLeftRegularAverage μ ψ v = ∫ k, ψ k • λ₂ k v ∂μ := rfl

omit [T2Space K] [SecondCountableTopology K] in
/-- An inverse left translation of the average acts by left multiplication
on the argument of the scalar weight. -/
theorem compactLeftRegular_compactLeftRegularAverage (g : K) (ψ : C(K, ℂ)) (v : H) :
    λ₂ g⁻¹ (compactLeftRegularAverage μ ψ v) =
      compactLeftRegularAverage μ (compactLeftTranslate g ψ) v := by
  simp only [compactLeftRegularAverage_apply,
    ← (λ₂ g⁻¹).integral_comp_comm (integrable_smul_compactLeftRegular μ ψ v), map_smul]
  rw [← integral_mul_left_eq_self (μ := μ) (fun k => ψ k • λ₂ g⁻¹ (λ₂ k v)) g]
  congr 1
  funext k
  change ψ (g * k) • ((λ₂ g⁻¹ * λ₂ (g * k)) v) = ψ (g * k) • λ₂ k v
  rw [← map_mul, inv_mul_cancel_left]

omit [T2Space K] [SecondCountableTopology K] in
/-- Continuous linear intertwiners of the compact regular action commute with
weighted averages. -/
theorem map_compactLeftRegularAverage (T : H →L[ℂ] H)
    (hT : ∀ k v, T (λ₂ k v) = λ₂ k (T v)) (ψ : C(K, ℂ)) (v : H) :
    T (compactLeftRegularAverage μ ψ v) = compactLeftRegularAverage μ ψ (T v) := by
  simp only [compactLeftRegularAverage_apply,
    ← T.integral_comp_comm (integrable_smul_compactLeftRegular μ ψ v), map_smul, hT]

end Langlands.Archimedean

namespace Langlands.RealReductive

open Langlands.Archimedean

-- Use the same real scalar restrictions as for the Haar derivative family.
attribute [local instance 1100] Module.complexToReal NormedSpace.complexToReal
attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  [T2Space (R.coverMaximalCompact p)] [CompactSpace (R.coverMaximalCompact p)]
  [SecondCountableTopology (R.coverMaximalCompact p)]
  [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]
  (μ : Measure (R.coverMaximalCompact p)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.realKAlgebra
local notation "H" => Lp V 2 μ
local notation "γ" => R.compactOneParameter p

/-- The left derivative family of a compact Haar average is obtained by
averaging with the corresponding left derivatives of the scalar weight. -/
def RealReductiveGroup.coverCompactL2AverageWords (ψ : C(K, ℂ)) : H →L[ℂ] (List 𝔨 → H) :=
  ContinuousLinearMap.pi fun w =>
    compactLeftRegularAverage μ (R.coverCompactLeftWordDerivative p w ψ)

omit [T2Space (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)]
  [IsProbabilityMeasure μ] in
theorem RealReductiveGroup.isCoverCompactL2LeftDerivativeFamily_coverCompactL2AverageWords
    (hp : IsFiniteCentralCover p) (ψ : C(K, ℂ)) (hψ : IsSmoothAlong γ ψ) (v : H) :
    R.IsCoverCompactL2LeftDerivativeFamily p μ (R.coverCompactL2AverageWords p μ ψ v) := by
  intro X w
  let A : C(K, ℂ) →L[ℂ] H := (compactLeftRegularAverage (V := V) μ).flip v
  have hd := (R.coverCompactLeftWordDerivative_properties p hp ψ hψ w).2 X
  simpa only [RealReductiveGroup.coverCompactL2AverageWords, ContinuousLinearMap.pi_apply,
    compactLeftRegular_compactLeftRegularAverage, A, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.flip_apply, Function.comp_def] using
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd

/-- A continuous linear representative of any left word of a compact Haar average. -/
def RealReductiveGroup.coverCompactL2AverageRepresentative (hp : IsFiniteCentralCover p)
    (ψ : C(K, ℂ)) (w : List 𝔨) : H →L[ℂ] C(K, V) :=
  (R.coverCompactL2DerivativeRepresentative p μ hp w).comp (R.coverCompactL2AverageWords p μ ψ)

/-- For a smooth weight, each continuous representative has the Haar class
obtained by averaging with the corresponding derivative. -/
theorem RealReductiveGroup.toLp_coverCompactL2AverageRepresentative (hp : IsFiniteCentralCover p)
    (ψ : C(K, ℂ)) (hψ : IsSmoothAlong γ ψ) (w : List 𝔨) (v : H) :
    ContinuousMap.toLp 2 μ ℂ (R.coverCompactL2AverageRepresentative p μ hp ψ w v) =
      compactLeftRegularAverage μ (R.coverCompactLeftWordDerivative p w ψ) v :=
  R.toLp_coverCompactL2DerivativeRepresentative p μ hp _
    (R.isCoverCompactL2LeftDerivativeFamily_coverCompactL2AverageWords p μ hp ψ hψ v) w

/-- Haar averaging against a smooth weight produces a smooth function. -/
theorem RealReductiveGroup.isSmoothAlong_coverCompactL2AverageRepresentative
    (hp : IsFiniteCentralCover p) (ψ : C(K, ℂ)) (hψ : IsSmoothAlong γ ψ) (v : H) :
    IsSmoothAlong γ (R.coverCompactL2AverageRepresentative p μ hp ψ [] v) :=
  R.isSmoothAlong_coverCompactL2DerivativeRepresentative p μ hp _
    (R.isCoverCompactL2LeftDerivativeFamily_coverCompactL2AverageWords p μ hp ψ hψ v)

/-- The left derivatives of the smooth average are the continuous
representatives constructed word by word. -/
theorem RealReductiveGroup.coverCompactLeftWordDerivative_coverCompactL2AverageRepresentative
    (hp : IsFiniteCentralCover p) (ψ : C(K, ℂ)) (hψ : IsSmoothAlong γ ψ) (w : List 𝔨) (v : H) :
    R.coverCompactLeftWordDerivative p w (R.coverCompactL2AverageRepresentative p μ hp ψ [] v) =
      R.coverCompactL2AverageRepresentative p μ hp ψ w v :=
  (R.eq_coverCompactLeftWordDerivative_of_family p
    (fun w => R.coverCompactL2AverageRepresentative p μ hp ψ w v)
    (R.hasDerivAt_coverCompactL2DerivativeRepresentative p μ hp _
      (R.isCoverCompactL2LeftDerivativeFamily_coverCompactL2AverageWords p μ hp ψ hψ v)) w).symm

end Langlands.RealReductive
