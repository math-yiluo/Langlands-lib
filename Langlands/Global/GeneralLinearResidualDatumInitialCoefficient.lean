import Langlands.Global.GeneralLinearResidualDatumWeightedShift
import Langlands.Global.GeneralLinearResidualIntervalCoefficientGrowth

/-! # The unweighted coefficient on the initial Euclidean plane -/
noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearGroupPoints
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open Langlands.Analysis
variable (F : Type) [Field F] [NumberField F]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "N" => (a + 1)
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
open GeneralLinearStandardFamily StandardParabolicFamily PrimitiveAdelicHeight
local notation "fam" => family F N
local notation "J" => blockIndex F N (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "pJ" => StandardParabolicFamily.p (family F N) J
local notation "hK" => isIwasawaCompact_p F N J
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.Automorphic.GroupSchemeFunctions PositiveRealTorus
open CuspidalPairPoles (IsTrivialOnSplitCentre)
local notation "K" => standardCompactPoints F N
local notation "dK" => compactHaarProbability F G K (IsIwasawaCompact.isCompact hK)
local notation "Y" => (Fin b → ℝ)
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : Mono (CommGroupScheme.groupHom ((fam).f J)).hom.hom.left :=
  ((fam).rootPresentation J).mono_groupHom_f

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)

/-- The unweighted Levi average in the Euclidean coordinates of the singleton chart. -/
def initialPlaneCoefficient (φ : AdelicGL F N → ℂ) (u : DatumCentreSpace d) (i : Fin C.l)
    (v : IntervalCentreEuclideanSpace (fun _ : Fin b => 1) (fun j => d j + 1)) : ℂ :=
  C.initialLeviAverage φ u i ((datumSingletonEquiv d).symm v)

theorem initialPlaneKernel_weighted (hb : 0 < b) (φ : AdelicGL F N → ℂ) (f : Y → ℂ)
    (u : DatumCentreSpace d) (i : Fin C.l) : C.initialPlaneKernel φ f u i =
      C.weightedPlaneKernel i (datumSingletonChart d hb) f u (C.initialPlaneCoefficient φ u i) := by
  funext v
  exact C.initialPlaneKernel_eq hb φ f u i v

private theorem scaledAverage_bounds {X Z V : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Z] [TopologicalSpace V] [FirstCountableTopology V]
    (ν : Measure X) [IsProbabilityMeasure ν] (c : ℂ) (T : V → Z) (hT : Continuous T)
    (g : X → Z → ℂ) (hc : Continuous (fun p : X × Z => g p.1 p.2)) {B : ℝ}
    (hb : ∀ k z, ‖g k z‖ ≤ B) :
    Continuous (fun v => c * ∫ k, g k (T v) ∂ν) ∧ ∀ v, ‖c * ∫ k, g k (T v) ∂ν‖ ≤ ‖c‖ * B := by
  constructor
  · refine continuous_const.mul (continuous_of_dominated (F := fun v k => g k (T v))
      (bound := fun _ => B) ?_ ?_ (integrable_const _) ?_)
    · intro v
      exact (hc.comp (continuous_id.prodMk (continuous_const (y := T v)))).aestronglyMeasurable
    · exact fun v => Filter.Eventually.of_forall fun k => hb k (T v)
    · exact Filter.Eventually.of_forall fun k => hc.comp ((continuous_const (y := k)).prodMk hT)
  · intro v
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hl : ∀ᵐ k ∂ν, ‖g k (T v)‖ ≤ B := Filter.Eventually.of_forall fun k => hb k (T v)
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hl

theorem exists_initialPlaneCoefficient_bounds [CompactSpace (AdeleQuotient F)]
    {S : ∀ j, CuspidalOperatorRealization F (d j)} {φ : AdelicGL F N → ℂ}
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ) :
    ∃ R : ℝ, ∀ u : DatumCentreSpace d, C.RegularAt R (C.centreEquiv.symm u) → ∀ i,
      Continuous (C.initialPlaneCoefficient φ u i) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ v, ‖C.initialPlaneCoefficient φ u i v‖ ≤ B) ∧
      IsPolynomiallyBoundedCoefficient (C.initialPlaneCoefficient φ u i) := by
  obtain ⟨R, hR⟩ := C.exists_leviFactor_bounds hS hφ
  refine ⟨R, fun u hu i => ?_⟩
  obtain ⟨hc, B, hB, hb⟩ := hR _ hu i
  let : IsProbabilityMeasure dK := compactHaarProbability_isProbabilityMeasure _ _ _ _
  let T := C.imaginaryEquiv.symm ∘ (datumSingletonEquiv d).symm
  have hT : Continuous T := C.imaginaryEquiv.symm.toContinuousLinearEquiv.continuous.comp
    (datumSingletonEquiv d).symm.toContinuousLinearEquiv.continuous
  obtain ⟨hcont, hbound⟩ := scaledAverage_bounds dK (C.scale : ℂ) T hT
    (C.leviFactor φ (C.centreEquiv.symm u) i) hc hb
  exact ⟨hcont, ⟨_, mul_nonneg (norm_nonneg _) hB, hbound⟩,
    hcont.measurable, ‖(C.scale : ℂ)‖ * B, 0, mul_nonneg (norm_nonneg _) hB,
    fun v => by rw [pow_zero, mul_one]; exact hbound v⟩

end DatumGramContour

open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
variable [CompactSpace (AdeleQuotient F)]

theorem HasHigherDatumContourExpansion.of_weightedEntries {a : ℕ}
    (h : ∀ (b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
      (S : ∀ i, CuspidalOperatorRealization F (d i)) (hb : 3 ≤ b),
      (∀ i, IsTrivialOnSplitCentre (S i)) → ∀ (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i)),
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
      ∀ (φ : AdelicGL F (a + 1) → ℂ), IsCuspidalDatumSection d hd S φ →
      ∀ (f : (Fin b → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) (R : ℝ),
        ∃ u : DatumCentreSpace d, C.RegularAt R (C.centreEquiv.symm u) ∧
          ((∀ i, IsPolynomiallyBoundedCoefficient (C.initialPlaneCoefficient φ u i)) →
          (∑ i, C.weightedEntry i (datumSingletonChart d (by omega)) f u (C.weylOrder hc i)
            (C.initialPlaneCoefficient φ u i)) ∈ intervalGramSpan b (HasCommonDatumClass F S))) :
    HasHigherDatumContourExpansion F a := by
  apply HasHigherDatumContourExpansion.of_initialPlanes
  intro b d hd S hb hS Q hQ φ hφ f hf hs C hc R
  obtain ⟨R', hR'⟩ := C.exists_initialPlaneCoefficient_bounds hS hφ
  obtain ⟨u, hu, hmem⟩ := h b d hd S hb hS Q hQ φ hφ f hf hs C hc (max R R')
  refine ⟨u, ParabolicRootPresentation.IsRegularParameter.mono _ _ _ (le_max_left R R') hu, fun _ => ?_⟩
  have hpoly := hR' u (ParabolicRootPresentation.IsRegularParameter.mono _ _ _ (le_max_right R R') hu)
  simp only [C.initialPlaneKernel_weighted (by omega)]
  exact hmem fun i => (hpoly i).2.2

end Langlands.Global.GeneralLinearResidual
