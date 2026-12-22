import Langlands.Global.HermitianDiagonalVolume

/-! # Computing the covolume factor on arbitrary plane orbit rectangles -/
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

open LeftCosetSpace Set
open scoped ENNReal

section Haar
variable {H L X : Type*} [Group H] [Group L] [MeasurableSpace H] [MeasurableSpace L]
    [MeasurableSpace X] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
    [SecondCountableTopology L] [BorelSpace L] {j : L →* H} {p : H → X} {μ : Measure H}
    {κ : Measure L} [κ.IsHaarMeasure] {ξ : Measure X}

theorem HasUniformOrbitScale.changeHaar (h : HasUniformOrbitScale j p μ κ ξ 1)
    (κ' : Measure L) [κ'.IsHaarMeasure] : ∃ s, HasUniformOrbitScale j p μ κ' ξ s := by
  obtain ⟨s,hs⟩ : ∃ s : NNReal, κ' = s • κ := ⟨_,isMulLeftInvariant_eq_smul κ' κ⟩
  have h0 : s ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hs
    exact NeZero.ne κ' hs
  have hm {R : Set H} {E : Set L} {O : Set X} (hr : IsOrbitRectangle j p R E O)
      (hR : MeasurableSet R) (hO : MeasurableSet O) : κ' E * ξ O = μ R * s := by
    rw [hs,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,mul_assoc,h.mass hr hR hO,
      mul_one,mul_comm]
  obtain ⟨_,_,R,E,O,hr,hR,hO,hr₀,hr₁,_⟩ := h.witness
  exact ⟨s,⟨⟨by exact_mod_cast h0,ENNReal.coe_ne_top,R,E,O,hr,hR,hO,hr₀,hr₁,hm hr hR hO⟩,
    fun hq ha ho => hm hq ha ho⟩⟩
end Haar

variable {ι D : Type} [Fintype ι] [DivisionRing D] [Algebra ℚ D] [Module.Finite ℚ D]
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
private local instance : T2Space G := by
  let : T2Space (planeIsometriesOver θ c ℝ) := pairingIsometryT2 ℝ _
  let : T2Space (planeIsometriesOver θ c Af) := pairingIsometryT2 Af _
  infer_instance
private local instance : LocallyCompactSpace G := by infer_instance
private local instance : SecondCountableTopology G := by infer_instance
private local instance : BorelSpace G := by infer_instance
private local instance : MeasurableMul₂ G := ContinuousMul.measurableMul₂
private local instance : MeasurableInv G := ContinuousInv.measurableInv
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance (b : D) : IsTopologicalGroup (adelicPlaneStabilizer θ c b) := by
  let : IsTopologicalGroup (planeIsometriesOver θ c ℝ) := pairingIsometryTopologicalGroup ℝ _
  let : IsTopologicalGroup (planeIsometriesOver θ c Af) := pairingIsometryTopologicalGroup Af _
  infer_instance

open LeftCosetSpace
private local instance : IsTopologicalGroup G := by
  let : IsTopologicalGroup (planeIsometriesOver θ c ℝ) := pairingIsometryTopologicalGroup ℝ _
  let : IsTopologicalGroup (planeIsometriesOver θ c Af) := pairingIsometryTopologicalGroup Af _
  infer_instance
private local instance : BorelSpace Z := by infer_instance
private local instance : SecondCountableTopology Z := by infer_instance

/-- The same factor relates rectangle masses and rational quotient masses.
The level is specified separately so the chosen representative can be used directly. -/
structure IsPlaneMassScale (μ : Measure (adelicPlaneIsometries θ c)) (z : D)
    (κ : Measure (adelicPlaneStabilizer θ c z)) (ξ : Measure (adelicPlaneSpace ι D))
    (s : ℝ≥0∞) : Prop where
  uniform : HasUniformOrbitScale (adelicPlaneInclusion θ c z) (planeProjection θ c z) μ κ ξ s
  mass : κ (fundamentalDomain _ (isDiscrete_planeDiagonal θ c z)) = μ (planeIsometryDomain θ c) * s

variable [Nonempty ι] (hc : ∀ j, θ (c j) = c j) (hu : ∀ j, IsUnit (c j)) (hθ : θ.IsSecondKind)
    {r : ℕ} (b : Basis (Fin r) ℚ (rationalLevels θ))
    {dx : Measure (ι → ℝ ⊗[ℚ] D)} {dw : Measure θ.realSkew} {dy : Measure (ℝ ⊗[ℚ] D)ˣ}
    {ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
local notation "ρ" => adelicPlaneFiber θ c dx dw dy ν

include hc hu hθ in
/-- Every stabilizer Haar measure has a uniform covolume factor for the normalized fibers. -/
theorem IsNormalizedPlaneFamily.exists_massScale
    (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (μ : Measure (adelicPlaneIsometries θ c)) [μ.IsHaarMeasure] (i : rationalLevels θ)
    (z : D) (hz : z = planeParameter θ i) (κ : Measure (adelicPlaneStabilizer θ c z))
    [κ.IsHaarMeasure] : ∃ s, IsPlaneMassScale θ c μ z κ (ρ i) s := by
  subst z
  have hd : ∀ t : D, t ≠ 0 → IsUnit t := fun _ => isUnit_iff_ne_zero.mpr
  have hf := finitePlaneStabilizers θ hθ c hc hu
  have := h.plane_rightInvariant e θ c b hc hu hθ hd hf μ
  have hr := h.ae_adelicPlaneOrbit e θ c b hc hu hθ hd
  have : IsFiniteMeasureOnCompacts (ρ i) := h.finite_fiber e θ c b hc hu hθ hd i
  obtain ⟨κ',hκ,_,_,hscale⟩ := (hf i).normalizedHaar θ c μ _ (ρ i)
    (h.adelic_ne_zero e θ c b hθ hd i) (hr i) (h.measurePreserving e θ c b hc hu hθ hd i)
  obtain ⟨s,hs⟩ := hscale.changeHaar κ
  exact ⟨s,hs,h.mass_eq_mul_scale e θ c μ hc hu b dx dw dy ν hθ hd hf hr i κ hs.witness⟩

end Langlands.Global.WeilSiegel
