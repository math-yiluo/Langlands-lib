import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitFibreIntegral
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitCutoffOrbit
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitSupport
import Langlands.TraceFormula.TwistedGeometricSide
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
open scoped CompactlySupported
open private exists_isCompatible_count_inf from Langlands.TraceFormula.TwistedGeometricSide
open private root_coroot_eval from Langlands.Covering.KazhdanPatterson.KPRankTwoSplitHeightLine
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private theorem affine_integral {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (f : X → ℂ) (w : X → ℝ) (a R : ℝ) (hf : Integrable f ν)
    (hw : Integrable (fun q => (w q : ℂ) * f q) ν) :
    (∫ q, (a : ℂ) * ((2 * R - w q : ℝ) : ℂ) * f q ∂ν) =
      (a : ℂ) * (2 * (R : ℂ) * (∫ q, f q ∂ν) - ∫ q, (w q : ℂ) * f q ∂ν) := by
  have h (q) : (a : ℂ) * ((2 * R - w q : ℝ) : ℂ) * f q =
      (a : ℂ) * (2 * (R : ℂ) * f q - (w q : ℂ) * f q) := by push_cast; ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub (hf.const_mul (2 * (R : ℂ))) hw, integral_const_mul]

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
local notation "Y" => corootVector D α₀
local notation "T" => StandardParabolicFamily.T 𝓕
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Γ" => canonicalRationalSubgroup F G
local notation "Z" => ordinaryDiagonal F
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "π₀" => leftQuotientMap Z
local notation "a₀" => rationalDiagonal F
private local instance : T2Space (N) :=
  (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F 2

theorem mem_ordinaryDiagonal_iff (s : Fin 2 → Fˣ) (hs : Function.Injective s) (x : N) :
    x ∈ Z ↔ x⁻¹ * (a₀ s).val * x = (a₀ s).val := by
  conv_lhs => rw [← centralizer_rationalDiagonal F s hs, mem_twistedCentralizer]
  rfl

theorem isClosed_ordinaryDiagonal_of_regular (s : Fin 2 → Fˣ) (hs : Function.Injective s) :
    IsClosed ((Z) : Set (↥N)) := by
  have he : ((Z) : Set (↥N)) = {x | x⁻¹ * (a₀ s).val * x = (a₀ s).val} :=
    Set.ext (mem_ordinaryDiagonal_iff F s hs)
  rw [he]
  exact isClosed_eq ((continuous_id.inv.mul continuous_const).mul continuous_id) continuous_const

/-- Restriction of a matrix test to a rational diagonal conjugacy class. -/
def splitOrbitTest (s : Fin 2 → Fˣ) (u : C_c(↥N, ℂ)) : LeftQuotient Z → ℂ :=
  LeftCosetSpace.lift Z (fun g => u (g⁻¹ * (a₀ s).val * g)) (fun z g => by
    have he : (a₀ s).val * z.val = z.val * (a₀ s).val :=
      congrArg Subtype.val (ordinaryDiagonal_commute F (a₀ s) z)
    simp only [mul_inv_rev, mul_assoc]
    rw [← mul_assoc (a₀ s).val, he, mul_assoc z.val, inv_mul_cancel_left])

theorem splitOrbitTest_mk (s : Fin 2 → Fˣ) (u : C_c(↥N, ℂ)) (g : N) :
    splitOrbitTest F s u (π₀ g) = u (g⁻¹ * (a₀ s).val * g) := rfl

theorem continuous_splitOrbitTest (s : Fin 2 → Fˣ) (u : C_c(↥N, ℂ)) :
    Continuous (splitOrbitTest F s u) :=
  (LeftCosetSpace.continuous_iff Z).mpr
    (u.continuous.comp ((continuous_id.inv.mul continuous_const).mul continuous_id))

theorem compact_splitOrbitTest (s : Fin 2 → Fˣ) (hs : Function.Injective s) (u : C_c(↥N, ℂ)) :
    ∃ S : Set (↥N), IsCompact S ∧ Function.support (splitOrbitTest F s u) ⊆ π₀ '' S := by
  obtain ⟨S,hS,h⟩ := exists_compact_split_conjugators F s hs (C := tsupport u) u.hasCompactSupport
  refine ⟨S,hS,?_⟩
  intro q
  induction q using Quotient.inductionOn with
  | _ g => exact fun hg => h g (subset_tsupport u hg)

attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "C" => splitQuotientCutoff F hK hρ
local notation "W" => translatedWeight F hK hρ

theorem isCompact_splitQuotientCutoff (b : H) (R : ℝ) : IsCompact (C b R) := by
  have hα := simpleRoots_singleton (𝓕) (borelRoot F) (borelRoot_unique F)
  have hY : 0 < RealTorusSpace.eval (T) α₀ Y := by rw [root_coroot_eval]; norm_num
  exact (periodQuotientHomeomorph F 1).isCompact_preimage.mpr
    ((LeftCosetSpace.rightTranslateHomeomorph Γ b).isCompact_preimage.mpr
      (isCompact_canonicalHeightCutoff hG hi (𝓕).generic D hK hρ α₀ Y hα hY R))

/-- The sum of the two translated heights as a function on the diagonal quotient. -/
def splitOrbitWeight (b : H) : LeftQuotient Z → ℝ :=
  LeftCosetSpace.lift Z (W b) (fun z g =>
    translatedWeight_diagonal F hK hρ b (a := z.val) (diagonalIdeles_val F z).symm g)

theorem splitOrbitWeight_mk (b : H) (g : N) : splitOrbitWeight F hK hρ b (π₀ g) = W b g := rfl

theorem continuous_splitOrbitWeight (b : H) : Continuous (splitOrbitWeight F hK hρ b) :=
  (LeftCosetSpace.continuous_iff Z).mpr (continuous_translatedWeight F hK hρ b)

variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)]
  [BorelSpace (AdelicGL.determinantNormOne F 2)]
  [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]

/-- Exact affine contribution of a regular split rational class to the truncated kernel. -/
theorem integral_splitOrbitSeries
    {μN : Measure (N)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
    {μZ : Measure (Z)} [μZ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZ]
    {νΔ : Measure (LeftQuotient Δ)} {νZ : Measure (LeftQuotient Z)}
    {νQ : Measure (LeftQuotient Λ)}
    (hνΔ : IsCompatible Δ μN Measure.count νΔ) (hνZ : IsCompatible Z μN μZ νZ)
    (hνQ : IsCompatible Λ μZ Measure.count νQ)
    (b : H) (s : Fin 2 → Fˣ) (hs : Function.Injective s) (u : C_c(↥N, ℂ)) :
    ∀ᶠ R : ℝ in atTop,
      IntegrableOn (rationalOrbitSeries Δ Z (splitOrbitTest F s u)) (C b R) νΔ ∧
      (∫ p in C b R, rationalOrbitSeries Δ Z (splitOrbitTest F s u) p ∂νΔ) =
        (splitDegreeFactor F νQ : ℂ) * (2 * (R : ℂ) * (∫ q, splitOrbitTest F s u q ∂νZ) -
          ∫ q, (splitOrbitWeight F hK hρ b q : ℂ) * splitOrbitTest F s u q ∂νZ) := by
  have hΔ : IsDiscrete ((Δ) : Set (↥N)) := SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
  have hcZ := isClosed_ordinaryDiagonal_of_regular F s hs
  let : T1Space (N) := T2Space.t1Space
  let : T2Space (LeftQuotient Z) := leftQuotient_t2Space _ hcZ
  let : R1Space (LeftQuotient Z) := T2Space.r1Space
  let : T2Space (LeftQuotient Δ) := leftQuotient_t2Space _ ((Δ).isClosed_of_isDiscrete hΔ)
  let δ : Δ := ⟨(a₀ s).val,rationalDiagonal_mem F s⟩
  obtain ⟨νL,hνL⟩ := exists_isCompatible_count_inf μN Δ Z
  have := hνL.regular
  have := hνZ.regular
  let f := splitOrbitTest F s u
  let w := splitOrbitWeight F hK hρ b
  have hw : Continuous (fun q => (w q : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_splitOrbitWeight F hK hρ b)
  have hf : Continuous f := continuous_splitOrbitTest F s u
  obtain ⟨S,hS,hSf⟩ := compact_splitOrbitTest F s hs u
  have hcomp : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (hS.image (LeftCosetSpace.continuous_mk Z)) hSf
  filter_upwards [integral_diagonalFibreMap F hK hρ hνQ b hS] with R hR
  have hC := isCompact_splitQuotientCutoff F hK hρ b R
  have hZ := mem_ordinaryDiagonal_iff F s hs
  have hfm := splitOrbitTest_mk F s u
  obtain ⟨hi₀,he⟩ := integral_rationalOrbitSeries Δ Z hΔ hνΔ hνL δ hZ u hfm hC
  refine ⟨hi₀,he.trans ?_⟩
  have hi₁ := integrable_cutoffOrbit Δ Z hΔ δ hZ u hfm hC νL
  refine (integral_cutoffOrbit Δ Z hΔ hcZ hνL hνZ hνQ hC.measurableSet hf.measurable hi₁ hSf
    (fun q => (splitDegreeFactor F νQ : ℂ) * ((2 * R - w q : ℝ) : ℂ)) ?_).trans ?_
  · intro g hg c
    exact (hR g hg c).2.trans (mul_assoc _ _ _).symm
  · exact affine_integral f w _ R (hf.integrable_of_hasCompactSupport hcomp)
      ((hw.mul hf).integrable_of_hasCompactSupport hcomp.mul_left)

end Langlands.KazhdanPatterson.RankTwoMoments
