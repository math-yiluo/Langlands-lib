import Langlands.Representation.Archimedean.CoverCompactL2DerivativeRepresentatives
import Mathlib.MeasureTheory.Function.L2Space

/-! # Lifting operators on Haar square-integrable functions to smooth functions -/

set_option autoImplicit false

noncomputable section

open Function MeasureTheory Multiplicative
open scoped InnerProductSpace

namespace Langlands.RealReductive

open Langlands.Analysis Langlands.Archimedean

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 1100] Module.complexToReal NormedSpace.complexToReal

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
  (hp : IsFiniteCentralCover p)

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.realKAlgebra
local notation "H" => Lp V 2 μ
local notation "J" => ContinuousMap.toLp (E := V) 2 μ ℂ
local notation "λ₂" => compactLeftRegular (V := V) μ
local notation "γ" => R.compactOneParameter p

/-- The Haar `L²` classes of the left word derivatives of a continuous function. -/
def RealReductiveGroup.coverCompactL2LeftWords (u : C(K, V)) (w : List 𝔨) : H :=
  J (R.coverCompactLeftWordDerivative p w u)

omit [T2Space (R.coverMaximalCompact p)] in
include hp in
/-- For a smooth function the Haar `L²` classes form a left derivative family. -/
theorem RealReductiveGroup.isCoverCompactL2LeftDerivativeFamily_coverCompactL2LeftWords
    (u : C(K, V)) (hu : IsSmoothAlong γ u) :
    R.IsCoverCompactL2LeftDerivativeFamily p μ (R.coverCompactL2LeftWords p μ u) := by
  intro X w
  have h := (R.coverCompactLeftWordDerivative_properties p hp u hu w).2 X
  simpa only [coverCompactL2LeftWords, comp_def, ContinuousLinearMap.coe_restrictScalars',
    compactLeftRegular_toLp, inv_inv] using
    ((J).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h

omit [T2Space (R.coverMaximalCompact p)] [CompactSpace (R.coverMaximalCompact p)]
  [SecondCountableTopology (R.coverMaximalCompact p)] [IsProbabilityMeasure μ]
  [CompleteSpace V] in
/-- A bounded operator commuting with the left regular action carries a Haar
`L²` derivative family to another such family. -/
theorem RealReductiveGroup.IsCoverCompactL2LeftDerivativeFamily.map
    {F : List 𝔨 → H} (hF : R.IsCoverCompactL2LeftDerivativeFamily p μ F)
    (T : H →L[ℂ] H) (hT : ∀ k v, T (λ₂ k v) = λ₂ k (T v)) :
    R.IsCoverCompactL2LeftDerivativeFamily p μ (T ∘ F) := by
  intro X w
  simpa only [comp_def, ContinuousLinearMap.coe_restrictScalars', hT] using
    (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hF X w)

/-- Lift a Haar `L²` operator by applying it to the left derivative classes
and recovering the representative of the resulting empty word. -/
def RealReductiveGroup.coverCompactL2SmoothMap (T : H →L[ℂ] H) (u : C(K, V)) :
    C(K, V) :=
  R.coverCompactL2DerivativeRepresentative p μ hp [] (T ∘ R.coverCompactL2LeftWords p μ u)

variable (T : Lp V 2 μ →L[ℂ] Lp V 2 μ)
  (hT : ∀ k v, T (compactLeftRegular μ k v) = compactLeftRegular μ k (T v))
  (u : C(R.coverMaximalCompact p, V)) (hu : IsSmoothAlong (R.compactOneParameter p) u)

include hT hu

/-- The lift of a left-translation intertwiner represents the action of the
operator in `L²` on smooth inputs. -/
theorem RealReductiveGroup.toLp_coverCompactL2SmoothMap :
    J (R.coverCompactL2SmoothMap p μ hp T u) = T (J u) := by
  let F := R.coverCompactL2LeftWords p μ u
  have hF := R.isCoverCompactL2LeftDerivativeFamily_coverCompactL2LeftWords p μ hp u hu
  exact R.toLp_coverCompactL2DerivativeRepresentative p μ hp (T ∘ F) (hF.map R p μ T hT) []

/-- The lifted operator takes smooth inputs to smooth functions along compact
one-parameter subgroups. -/
theorem RealReductiveGroup.isSmoothAlong_coverCompactL2SmoothMap :
    IsSmoothAlong γ (R.coverCompactL2SmoothMap p μ hp T u) := by
  let F := R.coverCompactL2LeftWords p μ u
  have hF := R.isCoverCompactL2LeftDerivativeFamily_coverCompactL2LeftWords p μ hp u hu
  exact R.isSmoothAlong_coverCompactL2DerivativeRepresentative p μ hp (T ∘ F)
    (hF.map R p μ T hT)

/-- Each left word of a lifted operator is continuous in the product of the
Haar `L²` derivative coordinates of its input. -/
theorem RealReductiveGroup.coverCompactLeftWordDerivative_coverCompactL2SmoothMap (w : List 𝔨) :
    R.coverCompactLeftWordDerivative p w (R.coverCompactL2SmoothMap p μ hp T u) =
      R.coverCompactL2DerivativeRepresentative p μ hp w (T ∘ R.coverCompactL2LeftWords p μ u) := by
  let F := R.coverCompactL2LeftWords p μ u
  have hF := R.isCoverCompactL2LeftDerivativeFamily_coverCompactL2LeftWords p μ hp u hu
  let D (l : List 𝔨) := R.coverCompactL2DerivativeRepresentative p μ hp l (T ∘ F)
  exact (R.eq_coverCompactLeftWordDerivative_of_family p D
    (R.hasDerivAt_coverCompactL2DerivativeRepresentative p μ hp (T ∘ F) (hF.map R p μ T hT))
      w).symm

end Langlands.RealReductive

namespace Langlands.Archimedean

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local notation "H" => Lp V 2 μ
local notation "λ₂" => compactLeftRegular (V := V) μ

/-- The orthogonal projection onto a left-invariant subspace of compact Haar
`L²` commutes with the left regular action. -/
theorem commute_starProjection_compactLeftRegular (S : Submodule ℂ H)
    [S.HasOrthogonalProjection] (hS : ∀ k v, v ∈ S → λ₂ k v ∈ S) (k : K) :
    Commute S.starProjection (λ₂ k) := by
  apply ContinuousLinearMap.ext
  intro v
  change S.starProjection (λ₂ k v) = λ₂ k (S.starProjection v)
  apply S.eq_starProjection_of_mem_of_inner_eq_zero (hS _ _ (S.starProjection_apply_mem _))
  intro w hw
  let L : H →ₗᵢ[ℂ] H := Lp.compMeasurePreservingₗᵢ ℂ (fun a : K => k⁻¹ * a)
    (measurePreserving_mul_left μ k⁻¹)
  have he : λ₂ k (λ₂ k⁻¹ w) = w := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [← map_sub, ← he]
  change ⟪L (v - S.starProjection v), L (λ₂ k⁻¹ w)⟫_ℂ = 0
  rw [L.inner_map_map]
  exact S.starProjection_inner_eq_zero _ _ (hS _ _ hw)

end Langlands.Archimedean
