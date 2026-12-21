import Langlands.Global.HermitianExtendedInvariance
import Langlands.Global.SimilitudeEqualDomains
import Langlands.Global.UniformOrbitScale

/-! # Covolumes of stabilizers in an extended Hermitian space -/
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
section Scales
open scoped ENNReal
variable {H L Y : Type*} [Group H] [Group L] [MeasurableSpace H] [MeasurableSpace L]
    [MeasurableSpace Y] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
    [SecondCountableTopology L] [BorelSpace L] {j : L →* H} {p : H → Y} {μ : Measure H}
    {κ : Measure L} [κ.IsHaarMeasure] {ξ : Measure Y} {s w : ℝ≥0∞} {S : Set L}

/-- Comparison with an orbit normalization of scale one. -/
theorem HasOrbitRectangleScale.mass_eq_of_normalized (hs : HasOrbitRectangleScale j p μ κ ξ s)
    (κ' : Measure L) [κ'.IsHaarMeasure] (hu : HasUniformOrbitScale j p μ κ' ξ 1)
    (hm : κ' S = w) : κ S = w * s := by
  apply hs.mass_eq
  intro R E O hq hR hO _ _ _ _
  have he := hu.mass hq hR hO
  rw [mul_one] at he
  have hscale := isMulLeftInvariant_eq_smul κ κ'
  rw [hscale,Measure.smul_apply,Measure.smul_apply,ENNReal.smul_def,ENNReal.smul_def,
    smul_eq_mul,smul_eq_mul,hm,mul_assoc _ _ (ξ O),he]
  ac_rfl

end Scales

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
private local instance : T2Space G := by
  let : T2Space (planeIsometriesOver θ c ℝ) := pairingIsometryT2 ℝ _
  let : T2Space (planeIsometriesOver θ c Af) := pairingIsometryT2 Af _
  infer_instance
private local instance : LocallyCompactSpace G := by infer_instance
private local instance : SecondCountableTopology G := by infer_instance
private local instance : BorelSpace G := by infer_instance
private local instance : MeasurableMul₂ G := ContinuousMul.measurableMul₂
private local instance : MeasurableInv G := ContinuousInv.measurableInv
variable (μ : Measure (adelicPlaneIsometries θ c))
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

/-- Finiteness of the covolume of the rational stabilizer for some Haar measure. -/
def HasFinitePlaneStabilizerVolume (z : D) : Prop :=
  ∃ κ : Measure (adelicPlaneStabilizer θ c z), ∃ v, κ.IsHaarMeasure ∧
    HasFiniteDomainMass (planeDiagonal θ c z) κ v

variable [Nonempty ι] [μ.IsHaarMeasure] [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure]
    [dy.IsHaarMeasure] (hθ : θ.IsSecondKind) (hd : ∀ t : D, t ≠ 0 → IsUnit t)
local notation "ρ" => adelicPlaneFiber θ c dx dw dy ν

include hc hu hθ hd in
/-- With the orbit product normalization each stabilizer has the same
covolume as the ambient isometry group. -/
theorem IsNormalizedPlaneFamily.stabilizer_mass
    (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (κ : ∀ i : rationalLevels θ, Measure (adelicPlaneStabilizer θ c (planeParameter θ i)))
    [∀ i, (κ i).IsHaarMeasure]
    (hp : ∀ i, IsOrbitProduct (adelicPlaneInclusion θ c (planeParameter θ i)) μ (κ i)
      (ρ i) (planeProjection θ c (planeParameter θ i)))
    (hf : ∀ i, κ i (fundamentalDomain _ (isDiscrete_planeDiagonal θ c (planeParameter θ i))) < ∞)
    (i : rationalLevels θ) :
    κ i (fundamentalDomain _ (isDiscrete_planeDiagonal θ c (planeParameter θ i))) =
      μ (planeIsometryDomain θ c) := by
  have : ∀ j, IsFiniteMeasureOnCompacts (ν j) := h.finite_on_compacts e θ c b
  have : ∀ j, IsFiniteMeasureOnCompacts (realPlaneMeasure θ c dx dw dy j) :=
    h.finite_real e θ c b hc hu hθ hd
  let a := (μ.restrict (planeIsometryDomain θ c)).real univ
  have ha : 0 ≤ a := measureReal_nonneg
  have hl := h.kernelLimit e θ c b hc hu hθ hd ha
  have hm := planeStabilizerMass_eq_of_phase e θ c μ hc hu b dx dw dy ν a hd κ hp hf hθ
    (h.ae_level e θ c b hc) ha (hl.isPlanePhaseMeasure e θ c b hc hu hθ hd μ)
    (fun _ hU => hl.hasTemperateGrowth e θ c b hc hu hθ hd hU) i (h.ne_zero e θ c b hθ hd i)
  have : ∀ j, IsFiniteMeasureOnCompacts (ρ j) := h.finite_fiber e θ c b hc hu hθ hd
  have : ∀ j, SFinite (ρ j) := fun _ => inferInstance
  have hvol := (planeVolume_finite_of_stabilizers θ c hc hu hd μ κ
    (ρ) hp hf).2
  refine hm.trans ?_
  change ENNReal.ofReal ((μ.restrict (planeIsometryDomain θ c)) univ).toReal = _
  rw [Measure.restrict_apply_univ,
    ENNReal.ofReal_toReal hvol.ne]

section Orbit
variable (z : D)
local notation "K" => adelicPlaneStabilizer θ c z
local notation "p" => planeProjection θ c z
local notation "incl" => adelicPlaneInclusion θ c z
local notation "v₀" => planeVectorDiagonal (planeLevelVector (ι := ι) θ z)

omit [IsSimpleRing D] [Nonempty ι] in
theorem planeProjection_left_mul (k : K) (y : G) : (p) ((incl) k * y) = (p) y := by
  unfold planeProjection
  rw [adelicPlaneAction_mul, (show adelicPlaneAction θ c ((incl) k) v₀ = v₀ from
    (mem_adelicPlaneInclusion_range θ c z _).mp ⟨k,rfl⟩)]

omit [IsSimpleRing D] [Nonempty ι] in
theorem exists_mul_of_planeProjection_eq (y w : G) (hyw : (p) y = (p) w) :
    ∃ k, y = (incl) k * w := by
  have h : y*w⁻¹ ∈ (incl).range := by
    apply (mem_adelicPlaneInclusion_range θ c z _).mpr
    unfold planeProjection at hyw ⊢
    rw [adelicPlaneAction_mul,hyw,← adelicPlaneAction_mul,mul_inv_cancel]
    rfl
  obtain ⟨a,ha⟩ := h
  exact ⟨a,by rw [ha,inv_mul_cancel_right]⟩

private local instance : IsTopologicalGroup G := by
  let : IsTopologicalGroup (planeIsometriesOver θ c ℝ) := pairingIsometryTopologicalGroup ℝ _
  let : IsTopologicalGroup (planeIsometriesOver θ c Af) := pairingIsometryTopologicalGroup Af _
  infer_instance
private local instance : BorelSpace Z := by infer_instance
private local instance : SecondCountableTopology Z := by infer_instance

variable [μ.IsMulRightInvariant]

omit [Nonempty ι] in
/-- An invariant measure concentrated on the orbit determines a Haar
normalization on the stabilizer, compatible with every orbit rectangle. -/
theorem HasFinitePlaneStabilizerVolume.normalizedHaar
    (h : HasFinitePlaneStabilizerVolume θ c z) (ξ : Measure Z)
    [IsFiniteMeasureOnCompacts ξ] (hn : ξ ≠ 0) (hr : ∀ᵐ x ∂ξ, x ∈ range (p))
    (ht : ∀ g, MeasurePreserving (adelicPlaneAction θ c g) ξ ξ) :
    ∃ κ : Measure K, κ.IsHaarMeasure ∧ IsOrbitProduct (incl) μ κ ξ (p) ∧
      κ (fundamentalDomain _ (isDiscrete_planeDiagonal θ c z)) < ∞ ∧
      HasUniformOrbitScale (incl) (p) μ κ ξ 1 := by
  obtain ⟨κ,v,hκ,hv⟩ := h
  have hdsc := isDiscrete_planeDiagonal θ c z
  have := hv.rightInvariant _ hdsc κ
  obtain ⟨s,hs⟩ := exists_uniformOrbitScale (incl) (p) μ κ ξ (NeZero.ne μ) (NeZero.ne κ) hn
    (continuous_adelicPlaneInclusion θ c z) (adelicPlaneInclusion_injective θ c z)
    (continuous_adelicPlaneAction θ c _) hr (planeProjection_left_mul θ c z)
    (exists_mul_of_planeProjection_eq θ c z)
    (fun g => ⟨adelicPlaneAction θ c g,ht g,fun y => adelicPlaneAction_mul θ c y g _⟩)
  obtain ⟨h₀,h₁,R,E,W,hR,hRm,hW,hμ₀,hμ₁,_⟩ := hs.witness
  let κ' := s⁻¹ • κ
  have hk : κ'.IsHaarMeasure := IsHaarMeasure.smul κ (ENNReal.inv_ne_zero.mpr h₁)
    (ENNReal.inv_ne_top.mpr h₀)
  have hmass {R₁ : Set G} {B : Set K} {O : Set Z} (hq : IsOrbitRectangle (incl) (p) R₁ B O)
      (ha : MeasurableSet R₁) (ho : MeasurableSet O) : κ' B * ξ O = μ R₁ := by
    unfold κ'
    rw [Measure.smul_apply, smul_eq_mul, mul_assoc, hs.mass hq ha ho,
      mul_left_comm, ENNReal.inv_mul_cancel h₀ h₁, mul_one]
  refine ⟨κ',hk, planeOrbitProduct θ c z μ κ' ξ hr ht R E W hR hRm hW hμ₀ hμ₁
    (hmass hR hRm hW), ?_, ⟨⟨one_ne_zero, ENNReal.one_ne_top,R,E,W,hR,hRm,hW,hμ₀,hμ₁,?_⟩,?_⟩⟩
  · unfold κ'
    rw [Measure.smul_apply, smul_eq_mul, hv.mass _ hdsc κ]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr h₀).lt_top hv.1.lt_top
  · rw [hmass hR hRm hW,mul_one]
  · intro R₁ B O hq ha ho
    rw [hmass hq ha ho,mul_one]

end Orbit

variable [μ.IsMulRightInvariant]

include hc hu hθ hd in
/-- The rectangle scale for an arbitrary Haar measure is the ratio of its
stabilizer covolume to the ambient covolume. -/
theorem IsNormalizedPlaneFamily.mass_eq_mul_scale
    (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (hf : ∀ i, HasFinitePlaneStabilizerVolume θ c (planeParameter θ i))
    (hr : ∀ i, ∀ᵐ x ∂ρ i, x ∈ range (planeProjection θ c (planeParameter θ i)))
    (i : rationalLevels θ) (κ : Measure (adelicPlaneStabilizer θ c (planeParameter θ i)))
    [κ.IsHaarMeasure] {s : ℝ≥0∞}
    (hs : HasOrbitRectangleScale (adelicPlaneInclusion θ c (planeParameter θ i))
      (planeProjection θ c (planeParameter θ i)) μ κ (ρ i) s) :
    κ (fundamentalDomain _ (isDiscrete_planeDiagonal θ c (planeParameter θ i))) =
      μ (planeIsometryDomain θ c) * s := by
  have : ∀ j, IsFiniteMeasureOnCompacts (ρ j) := h.finite_fiber e θ c b hc hu hθ hd
  have ha (j : rationalLevels θ) := (hf j).normalizedHaar θ c μ _ (ρ j)
    (h.adelic_ne_zero e θ c b hθ hd j) (hr j) (h.measurePreserving e θ c b hc hu hθ hd j)
  let κ' := fun j => (ha j).choose
  have hk : ∀ j, (κ' j).IsHaarMeasure := fun j => (ha j).choose_spec.1
  have hm := h.stabilizer_mass e θ c μ hc hu b dx dw dy ν hθ hd κ'
    (fun j => (ha j).choose_spec.2.1) (fun j => (ha j).choose_spec.2.2.1) i
  exact hs.mass_eq_of_normalized (κ' i) (ha i).choose_spec.2.2.2 hm

end Langlands.Global.WeilSiegel
