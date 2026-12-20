import Langlands.Global.HermitianExtendedEquality

/-! # Stabilizer masses from adelic products of plane measures -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
variable (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "G" => adelicPlaneIsometries θ c
attribute [local instance] planeIsometriesOver_locallyCompact planeStabilizer_locallyCompact
  planeStabilizer_secondCountable
private local instance : SecondCountableTopology G := by infer_instance
private local instance : BorelSpace G := by infer_instance
private local instance : MeasurableMul₂ G := ContinuousMul.measurableMul₂
private local instance : MeasurableInv G := ContinuousInv.measurableInv
variable (μ : Measure (adelicPlaneIsometries θ c))
local notation "ξ" => planeThetaMeasure θ c μ
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
variable {r : ℕ} [IsSimpleRing D] (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (b : Basis (Fin r) ℚ (rationalLevels θ))
private local instance (b : D) : IsTopologicalGroup (adelicPlaneStabilizer θ c b) := by
  let : IsTopologicalGroup (planeIsometriesOver θ c ℝ) := pairingIsometryTopologicalGroup ℝ _
  let : IsTopologicalGroup (planeIsometriesOver θ c Af) := pairingIsometryTopologicalGroup Af _
  infer_instance

open LeftCosetSpace
variable (dx : Measure (ι → ℝ ⊗[ℚ] D)) (dw : Measure θ.realSkew) (dy : Measure (ℝ ⊗[ℚ] D)ˣ)
    (ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ)))
    (m : rationalLevels θ → ℝ) (a : ℝ)

/-- Weighted sum of the real and finite orbital products over rational levels. -/
def adelicPlaneMeasure : Measure Z :=
  Measure.sum fun i => ENNReal.ofReal (m i) • (realPlaneMeasure θ c dx dw dy i).prod (ν i)

variable [∀ i, SFinite (ν i)]

omit [Module.Finite ℚ D] [IsSimpleRing D] in
theorem planeBoxMeasure_adelicPlaneMeasure (U : Set Xf) (hU : MeasurableSet U) :
    planeBoxMeasure (adelicPlaneMeasure θ c dx dw dy ν m) U =
      realPlaneMeasureSum θ c dx dw dy U ν m := by
  ext s hs
  rw [planeBoxMeasure, Measure.map_apply measurable_fst hs,
    Measure.restrict_apply (measurable_fst hs), adelicPlaneMeasure, realPlaneMeasureSum,
    Measure.sum_apply _ ((measurable_fst hs).inter (measurable_snd hU)), Measure.sum_apply _ hs]
  refine tsum_congr fun i => ?_
  rw [Measure.smul_apply, Measure.smul_apply,
    show (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' U : Set (X × Xf)) = s ×ˢ U from rfl,
    Measure.prod_prod, smul_eq_mul, smul_eq_mul, mul_comm _ (ν i U), mul_assoc]

variable [μ.IsHaarMeasure] (hd : ∀ t : D, t ≠ 0 → IsUnit t)
    (κ : ∀ i : rationalLevels θ, Measure (adelicPlaneStabilizer θ c (planeParameter θ i)))
    [∀ i, (κ i).IsHaarMeasure]
    [∀ i, IsFiniteMeasureOnCompacts (realPlaneMeasure θ c dx dw dy i)]
    (hp : ∀ i, IsOrbitProduct (adelicPlaneInclusion θ c (planeParameter θ i)) μ (κ i)
      ((realPlaneMeasure θ c dx dw dy i).prod (ν i)) (planeProjection θ c (planeParameter θ i)))
    (hf : ∀ i, κ i (fundamentalDomain _ (isDiscrete_planeDiagonal θ c (planeParameter θ i))) < ∞)
local notation "M" => fun i => κ i (fundamentalDomain _ (isDiscrete_planeDiagonal θ c (planeParameter θ i)))
local notation "ρ" => adelicPlaneMeasure θ c dx dw dy ν (fun _ => a)

include hc hu hd hp hf in
theorem planeThetaMeasure_eq_adelicPlaneMeasure :
    (ξ) = adelicPlaneMeasure θ c dx dw dy ν (fun i => ((M) i).toReal) := by
  rw [planeThetaMeasure_unfold θ c hc hu hd μ κ
    (fun i => (realPlaneMeasure θ c dx dw dy i).prod (ν i)) hp]
  apply congrArg Measure.sum
  funext i
  exact congrArg (fun w : ℝ≥0∞ => w • (realPlaneMeasure θ c dx dw dy i).prod (ν i))
    (ENNReal.ofReal_toReal (hf i).ne).symm

variable [Nonempty ι] [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    [∀ i, IsFiniteMeasureOnCompacts (ν i)]

include hc hu b hd hp hf in
/-- The phase identity for constant orbital weights determines each detected
stabilizer mass, provided the stabilizers have finite covolumes. -/
theorem planeStabilizerMass_eq_of_phase (hθ : θ.IsSecondKind)
    (hν : ∀ i, ∀ᵐ x ∂ν i, planeValueOver θ c (FiniteAdeles ℚ) x = finiteLevel θ i)
    (ha : 0 ≤ a) (hρ : IsPlanePhaseMeasure e θ c μ (ρ))
    (hg : ∀ U : AddSubgroup Xf, IsCompact (U : Set Xf) → (planeBoxMeasure (ρ) U).HasTemperateGrowth)
    (i : rationalLevels θ) (hi : ν i ≠ 0) : (M) i = ENNReal.ofReal a := by
  have hξ := (planeVolume_finite_of_stabilizers θ c hc hu hd μ κ
    (fun i => (realPlaneMeasure θ c dx dw dy i).prod (ν i)) hp hf).1
  have hb : HasPlaneBoxMeasures θ c dx dw dy ν (fun i => ((M) i).toReal) (ξ) := by
    intro U hU
    refine ⟨?_,planeThetaMeasure_growth θ c μ hc hu hξ U hU⟩
    rw [planeThetaMeasure_eq_adelicPlaneMeasure θ c μ hc hu dx dw dy ν hd κ hp hf]
    exact planeBoxMeasure_adelicPlaneMeasure θ c dx dw dy ν _ U hU.measurableSet
  have hb' : HasPlaneBoxMeasures θ c dx dw dy ν (fun _ => a) (ρ) := fun U hU =>
    ⟨planeBoxMeasure_adelicPlaneMeasure θ c dx dw dy ν _ U hU.measurableSet,hg U hU⟩
  have he := hρ.mass_eq e θ c μ hc hu b hd hθ hξ dx dw dy ν _ a hν
    (fun _ => ENNReal.toReal_nonneg) ha hb hb' i hi
  exact (ENNReal.ofReal_toReal (hf i).ne).symm.trans (congrArg ENNReal.ofReal he)

end Langlands.Global.WeilSiegel
