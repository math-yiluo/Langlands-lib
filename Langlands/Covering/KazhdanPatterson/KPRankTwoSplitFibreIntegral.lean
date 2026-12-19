import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitCutoffFibre
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitDegreeMeasure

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
local notation "e" => adelicHomeomorph F 2
local notation "δ" => GroupScheme.GeneralLinear.diagonalMatrixUnits (n := Fin 2) (Adeles F)
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "mk₀" => Quotient.mk (QuotientGroup.rightRel Δ)
open scoped Pointwise
open private full_eq_one_of_degree_zero from Langlands.Covering.KazhdanPatterson.KPRankTwoSplitIdeleTorus
local notation "Z" => ordinaryDiagonal F
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "Q" => LeftQuotient Λ
local notation "π₀" => leftQuotientMap Λ
local notation "d" => diagonalQuotientDegree F

/-- The rational class of a base point translated on the left by the split centralizer. -/
def diagonalFibreMap (g : N) : Q → LeftQuotient Δ :=
  descend Λ (fun x => mk₀ (x.val * g)) (fun a x => by
    rw [Subgroup.coe_mul, mul_assoc]
    exact LeftCosetSpace.mk_subgroup_mul Δ ⟨a.val.val,a.property⟩ (x.val * g))

theorem diagonalFibreMap_mk (g : N) (x : Z) :
    diagonalFibreMap F g (π₀ x) = mk₀ (x.val * g) := rfl

theorem splitLog_diagonalIdeles_zero {y : Z} (hy : diagonalDegree F y = 0) (i : Fin 2) :
    splitLog F (diagonalIdeles F y i) = 0 := by
  rw [splitLog, full_eq_one_of_degree_zero F hy, Units.val_one, NNReal.coe_one, Real.log_one]

attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "C" => splitQuotientCutoff F hK hρ
local notation "W" => translatedWeight F hK hρ
local notation "z" => splitHeight F hK hρ
local notation "I₀" => splitCutoffFibre F hK hρ

theorem translatedHeight_degree_zero (b : H) {y : Z} (hy : diagonalDegree F y = 0) (g : N) :
    z (translatedBase F b (y.val * g)) = z (translatedBase F b g) ∧
    z (splitSwap F * translatedBase F b (y.val * g)) = z (splitSwap F * translatedBase F b g) := by
  rw [translatedBase_mul, ← diagonalIdeles_val F y, ← mul_assoc, splitSwap_diagonal, mul_assoc,
    cutoffCoordinate_diagonal, cutoffCoordinate_diagonal]
  simp only [splitLog_diagonalIdeles_zero F hy, sub_zero, zero_div, zero_add, and_self]

/-- For all sufficiently large cutoffs the whole diagonal fibre is cut out by the
real interval on the coroot line, uniformly for base points in a compact set. -/
theorem diagonalFibreMap_preimage (b : H) {A : Set (↥N)} (hA : IsCompact A) :
    ∀ᶠ R : ℝ in atTop, ∀ g ∈ A,
      diagonalFibreMap F g ⁻¹' C b R = (d) ⁻¹' I₀ b R g := by
  obtain ⟨B,hB,hB₀,h⟩ := exists_compact_diagonal_reduction F
  have hBA := (hB.image (continuous_subtype_val (p := fun x => x ∈ Z))).mul hA
  filter_upwards [splitCutoffFibre_interval F hK hρ b hA,
    splitCutoffFibre_interval F hK hρ b hBA] with R hR hR'
  intro g hg
  ext q
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  obtain ⟨a,ha,y,hy,hxy⟩ := h x
  have he : I₀ b R (y.val * g) = I₀ b R g := by
    obtain ⟨h₁,h₂⟩ := translatedHeight_degree_zero F hK hρ b (hB₀ y hy) g
    rw [(hR' _ (mul_mem_mul (mem_image_of_mem _ hy) hg)).1, (hR g hg).1, h₁, h₂]
  change diagonalFibreMap F g (π₀ x) ∈ C b R ↔ diagonalDegree F x ∈ I₀ b R g
  have hax : π₀ (a * x) = π₀ x := LeftCosetSpace.mk_subgroup_mul Λ ⟨a,ha⟩ x
  rw [← hax, hxy, diagonalFibreMap_mk, Subgroup.coe_mul, mul_assoc, ← he]
  rfl

variable [MeasurableSpace (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))]
  [BorelSpace (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))]
variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)]
  [BorelSpace (AdelicGL.determinantNormOne F 2)]

/-- Affine formula for the actual rational diagonal quotient, including its Haar factor. -/
theorem integral_diagonalFibreMap {μZ : Measure (Z)} {νQ : Measure (Q)}
    (hν : IsCompatible Λ μZ Measure.count νQ) (b : H) {A : Set (↥N)} (hA : IsCompact A) :
    ∀ᶠ R : ℝ in atTop, ∀ g ∈ A, ∀ c : ℂ,
      Integrable (fun q => (C b R).indicator (fun _ => c) (diagonalFibreMap F g q)) νQ ∧
      (∫ q, (C b R).indicator (fun _ => c) (diagonalFibreMap F g q) ∂νQ) =
        (splitDegreeFactor F νQ : ℂ) * (((2 * R - W b g : ℝ) : ℂ) * c) := by
  filter_upwards [diagonalFibreMap_preimage F hK hρ b hA,
    integral_splitCutoffFibre F hK hρ b hA] with R hR hR'
  intro g hg c
  have he : (fun q => (C b R).indicator (fun _ => c) (diagonalFibreMap F g q)) =
      fun q => (I₀ b R g).indicator (fun _ => c) (d q) := by
    funext q
    have hm : diagonalFibreMap F g q ∈ C b R ↔ d q ∈ I₀ b R g := Set.ext_iff.mp (hR g hg) q
    simp only [Set.indicator, hm]
  obtain ⟨hi,heq⟩ := hR' g hg c
  rw [he, ← heq]
  exact integral_diagonalQuotientDegree F hν hi

end Langlands.KazhdanPatterson.RankTwoMoments
