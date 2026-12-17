import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitHeightLine
import Langlands.Covering.KazhdanPatterson.KPRankTwoCanonicalHeight
import Langlands.Covering.KazhdanPatterson.KPRankTwoPeriodKernel
import Langlands.Global.AdelicSplitCentreUnitaryCharacter
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula Langlands.QuotientIntegration
  JacquetLanglands

variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "ι₀" => StandardParabolicFamily.i 𝓕
local notation "ν₀" => StandardParabolicFamily.ν 𝓕
local notation "Y" => corootVector D α₀
local notation "T" => StandardParabolicFamily.T 𝓕
local notation "e" => adelicHomeomorph F 2
local notation "δ" => GroupScheme.GeneralLinear.diagonalMatrixUnits (n := Fin 2) (Adeles F)
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Γ" => canonicalRationalSubgroup F G
local notation "m₁" => LeftCosetSpace.mk (rationalNormOneSubgroup F G)
local notation "mk₀" => Quotient.mk (QuotientGroup.rightRel Δ)
local notation "j₀" => periodQuotientHomeomorph F 1
local notation "φ" => canonicalNormOneQuotientHomeomorph F G hG
local notation "p" => normOneAdelicHomeomorph F 2
local notation "τ" => LeftCosetSpace.rightTranslate Γ
local notation "d" => intrinsicNormOneDecomposition F G hG

/-- Remove the positive central factor of a right translation. -/
def normOneTranslation (b : H) : normOneSubgroup F G := ((d).symm b).2

theorem normOneTranslation_mk (b x : H) :
    LeftCosetSpace.mk Γ (x * b) = LeftCosetSpace.mk Γ (x * (normOneTranslation F b).val) := by
  obtain ⟨⟨a,u⟩,rfl⟩ := (d).surjective b
  rw [normOneTranslation, ContinuousMulEquiv.symm_apply_apply, intrinsicNormOneDecomposition_apply,
    ← positiveCentreEquiv_coe F G hG]
  let z := positiveCentreEquiv F G hG a
  have hz : z.val ∈ Γ := subgroup_le_rationalSubgroup F G _ _ z.property
  change LeftCosetSpace.mk Γ (x * (z.val * u.val)) = LeftCosetSpace.mk Γ (x * u.val)
  rw [← mul_assoc, Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G z.property) x,
    mul_assoc]
  exact LeftCosetSpace.mk_subgroup_mul Γ ⟨z.val,hz⟩ _

/-- Scheme point for a matrix after right translation, in norm-one coordinates. -/
def translatedBase (b : H) (x : N) : H := (e).symm x.val * (normOneTranslation F b).val

theorem continuous_translatedBase (b : H) : Continuous (translatedBase F b) :=
  ((e).symm.continuous.comp continuous_subtype_val).mul continuous_const

theorem translatedBase_mul (b : H) (a x : N) :
    translatedBase F b (a * x) = (e).symm a.val * translatedBase F b x := by
  rw [translatedBase, Subgroup.coe_mul, map_mul, mul_assoc, translatedBase]

attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))

/-- Pull the translated canonical cutoff back to rational matrix classes. -/
def splitQuotientCutoff (b : H) (R : ℝ) : Set (LeftQuotient Δ) :=
  (j₀) ⁻¹' ((τ b) ⁻¹' canonicalHeightCutoff hG hi hK hρ α₀ Y R)

/-- The affine correction evaluated on the translated base point. -/
def translatedWeight (b : H) (x : N) : ℝ := splitWeight F hK hρ (translatedBase F b x)

local notation "C" => splitQuotientCutoff F hK hρ
local notation "W" => translatedWeight F hK hρ
local notation "z" => splitHeight F hK hρ

theorem continuous_translatedWeight (b : H) : Continuous (W b) :=
  (continuous_splitWeight F hK hρ).comp (continuous_translatedBase F b)

theorem translatedWeight_diagonal (b : H) {a : N} {u : Fin 2 → Ideles F}
    (ha : a.val = δ u) (x : N) : W b (a * x) = W b x := by
  rw [translatedWeight, translatedBase_mul, ha, splitWeight_diagonal, translatedWeight]

theorem mem_splitQuotientCutoff (b : H) (R : ℝ) (x : N) :
    mk₀ x ∈ C b R ↔ translatedBase F b x ∈ HeightCutoff hi hK hρ α₀ Y R := by
  rw [splitQuotientCutoff, mem_preimage, mem_preimage, periodQuotientHomeomorph_mk,
    LeftCosetSpace.rightTranslate_mk, normOneTranslation_mk, translatedBase]
  obtain ⟨y,rfl⟩ := (p).surjective x
  rw [normOneAdelicHomeomorph_val, ContinuousMulEquiv.symm_apply_apply]
  have h : φ (m₁ (y * normOneTranslation F b)) =
      LeftCosetSpace.mk Γ (y.val * (normOneTranslation F b).val) := by
    rw [coe_canonicalNormOneQuotientHomeomorph, normOneToQuotient_mk, Subgroup.coe_mul]
  rw [← h, canonicalHeightCutoff, (φ).injective.mem_set_image, mem_quotientCutoff, Subgroup.coe_mul]

/-- The allowed line parameters at a norm-one matrix representative. -/
def splitCutoffFibre (b : H) (R : ℝ) (x : N) : Set ℝ :=
  {t | mk₀ (splitAxis F t * x) ∈ C b R}
local notation "I₀" => splitCutoffFibre F hK hρ

theorem splitCutoffFibre_interval (b : H) {B : Set (↥N)} (hB : IsCompact B) :
    ∀ᶠ R : ℝ in atTop, ∀ x ∈ B,
      I₀ b R x = Icc (z (splitSwap F * translatedBase F b x) - R) (R - z (translatedBase F b x)) ∧
      volume.real (I₀ b R x) = 2 * R - W b x := by
  filter_upwards [splitAxis_interval F hK hρ (hB.image (continuous_translatedBase F b))] with R hR
  intro x hx
  have he : I₀ b R x = {t | (e).symm (splitAxis F t).val * translatedBase F b x ∈
      HeightCutoff hi hK hρ α₀ Y R} := by
    ext t
    simp only [splitCutoffFibre, mem_ofPred_eq, mem_splitQuotientCutoff, translatedBase_mul]
  rw [he, translatedWeight]
  exact hR _ (mem_image_of_mem _ hx)

/-- Integration over the real factor of a split orbit, with a constant orbital value. -/
theorem integral_splitCutoffFibre (b : H) {B : Set (↥N)} (hB : IsCompact B) :
    ∀ᶠ R : ℝ in atTop, ∀ x ∈ B, ∀ c : ℂ,
      Integrable ((I₀ b R x).indicator (fun _ => c)) ∧
      (∫ t : ℝ, (I₀ b R x).indicator (fun _ => c) t) = ((2 * R - W b x : ℝ) : ℂ) * c := by
  filter_upwards [splitCutoffFibre_interval F hK hρ b hB] with R hR
  intro x hx c
  obtain ⟨he,hv⟩ := hR x hx
  have hm : MeasurableSet (I₀ b R x) := by rw [he]; exact measurableSet_Icc
  constructor
  · rw [integrable_indicator_iff hm, he]
    exact integrableOn_const (isCompact_Icc.measure_lt_top).ne
  · rw [integral_indicator hm, setIntegral_const, hv, Complex.real_smul]

end Langlands.KazhdanPatterson.RankTwoMoments
