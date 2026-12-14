import Langlands.Shimura.Unitary.HarrisClozelCompletionStandard
import Langlands.Representation.Hecke.LevelHeckeCornerComparisonProof

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Langlands.HarmonicAnalysis
open MeasureTheory Langlands.Hecke Langlands.Global Langlands.Automorphic
open Langlands.Unramified Langlands.Correspondence

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal LevelHecke UnitaryFundamentalLemma

section Level

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (a : LevelHeckeAlgebra ℚ K.toSubgroup)

/-- The locally constant test of a rational level element, without a volume factor. -/
def rationalTest : SchwartzBruhat G :=
  ⟨complexHeckeFunction a, (isRationalLevelTest_hecke hK a).locallyConstant K.isOpen,
    (isRationalLevelTest_hecke hK a).compact⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)

local notation "aC" => changeCoefficientRing K.toSubgroup (algebraMap ℚ ℂ) a
local notation "T" => HeckeAlgebra.Corner.toHeckeAlgebra μ K hK (LevelCorner.toCorner μ K hK aC)
local notation "e" => HeckeAlgebra.normalizedIndicator μ K hK

theorem rationalTest_corner : HeckeAlgebra.toTestFunction μ T =
    (μ.real (K : Set G) : ℂ)⁻¹ • rationalTest K hK a := by
  ext x
  change LevelCorner.toCorner μ K hK aC x = _
  rw [LevelCorner.toCorner_apply]
  rfl

omit [T2Space G] in
private theorem scalar_iff_corner (b : ℂ) :
    (∀ v : fixedVectors ρ K.toSubgroup, aC • v = b • v) ↔
      heckeAction μ ρ hρ T = b • heckeAction μ ρ hρ e := by
  have ht : T * e = T := HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant μ K hK _
    (LevelCorner.toCorner μ K hK aC).property.2
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    have he := congrArg Subtype.val (h (fixedProjection μ ρ hρ K hK v))
    rw [LevelCorner.toCorner_action μ K hK ρ hρ, fixedProjection_apply] at he
    change (heckeAction μ ρ hρ T * heckeAction μ ρ hρ e) v = _ at he
    rw [← map_mul, ht] at he
    exact he
  · intro h v
    apply Subtype.ext
    rw [LevelCorner.toCorner_action μ K hK ρ hρ, h, LinearMap.smul_apply,
      heckeAction_normalizedIndicator_of_fixed μ ρ hρ K hK v.property]
    rfl

/-- A scalar on the level space gives the same multiple of the subgroup operator
on the whole representation for any Haar normalization, and conversely. -/
theorem scalar_iff_integrated (b : ℂ) :
    (∀ v : fixedVectors ρ K.toSubgroup, aC • v = b • v) ↔
      integratedAction μ ρ hρ (rationalTest K hK a) =
        b • integratedAction μ ρ hρ (TestFunction.subgroupIndicator K hK) := by
  rw [scalar_iff_corner K hK a μ ρ hρ]
  change integratedAction μ ρ hρ (HeckeAlgebra.toTestFunction μ T) =
    b • integratedAction μ ρ hρ ((μ.real (K : Set G) : ℂ)⁻¹ • TestFunction.subgroupIndicator K hK) ↔ _
  rw [rationalTest_corner, map_smul, map_smul, smul_comm b]
  exact (smul_right_injective _ (inv_ne_zero (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hK))).eq_iff

end Level

section Standard

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p r : ℕ} [Fact p.Prime] (F : PadicField p)

theorem rationalStandardHecke_corner (i : Fin (r + 2)) :
    LevelCorner.toCorner (sphericalHaar F r) (sphericalOpenSubgroup F r)
      (sphericalOpenSubgroup_isCompact F r)
      (changeCoefficientRing (sphericalSubgroup F r) (algebraMap ℚ ℂ) (rationalStandardHecke F r i)) =
        standardHeckeElement F r i := by
  apply Subtype.ext
  apply HeckeAlgebra.ext
  intro x
  refine (LevelCorner.toCorner_apply (sphericalHaar F r) (sphericalOpenSubgroup F r)
    (sphericalOpenSubgroup_isCompact F r) (changeCoefficientRing (sphericalSubgroup F r)
      (algebraMap ℚ ℂ) (rationalStandardHecke F r i)) x).trans ?_
  rw [sphericalHaar_real_self, Complex.ofReal_one, inv_one, one_mul]
  exact rationalStandardHecke_apply F r i x

theorem standard_cornerAction_eq_level {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V) (hρ : IsSmooth ρ)
    (i : Fin (r + 2)) (v : fixedVectors ρ (sphericalSubgroup F r)) :
    cornerAction (sphericalHaar F r) ρ hρ (sphericalOpenSubgroup F r)
      (sphericalOpenSubgroup_isCompact F r) (standardHeckeElement F r i) v =
      changeCoefficientRing (sphericalSubgroup F r) (algebraMap ℚ ℂ) (rationalStandardHecke F r i) • v := by
  rw [← rationalStandardHecke_corner F]
  apply Subtype.ext
  exact (LevelCorner.toCorner_action (sphericalHaar F r) (sphericalOpenSubgroup F r)
    (sphericalOpenSubgroup_isCompact F r) ρ hρ _ v).symm

end Standard

variable {K : Type} [Field K] [NumberField K] {w : Global.FinitePlace K} {r : ℕ}
  (π : LocalRealization K (r + 1) w)

attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup

local notation "F" => CompletionPadic.padicField w

theorem standardHeckeOperator_eq_level (i : Fin (r + 2)) (v : π.SphericalVectors) :
    π.standardHeckeOperator i v =
      changeCoefficientRing (sphericalSubgroup F r) (algebraMap ℚ ℂ) (rationalStandardHecke F r i) • v := by
  exact standard_cornerAction_eq_level F π.representation π.isSmooth_canonical i v

end Langlands.Shimura.HarrisClozel
