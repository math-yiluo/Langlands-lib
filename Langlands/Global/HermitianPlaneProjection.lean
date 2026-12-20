import Langlands.Global.HermitianPlaneRow
import Langlands.Global.LeftCosetFundamentalDomain
import Langlands.Global.OrbitRectangle

/-! # Ambient isometry domains and integration along a plane orbit -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module MeasureTheory MeasureTheory.Measure Set Topology
open scoped TensorProduct Classical ENNReal
namespace Langlands.Global.WeilSiegel
open LeftCosetSpace

variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    (θ : AlgebraInvolution ℚ D) (c : ι → D) (b : D)
section Scalar
variable (S : Type) [CommRing S] [Algebra ℚ S] [TopologicalSpace S] [IsTopologicalRing S]
local notation "E" => S ⊗[ℚ] D
local notation "G₀" => planeIsometriesOver θ c S
local notation "K₀" => extendedPlaneStabilizer θ c b S
private local instance : TopologicalSpace E := moduleTopology S E
private local instance : IsModuleTopology S E := ⟨rfl⟩
private local instance : IsTopologicalRing E := IsModuleTopology.isTopologicalRing S E

/-- Basis coordinates for the scalar extension of the coefficient algebra. -/
def planeCoefficientCoordinates : E ≃ₜ (Fin (finrank ℚ D) → S) :=
  let e := ((finBasis ℚ D).baseChange S).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance [T2Space S] : T2Space E := (planeCoefficientCoordinates (D := D) S).symm.t2Space

theorem planeStabilizer_secondCountable [SecondCountableTopology S] : SecondCountableTopology K₀ :=
  IsEmbedding.subtypeVal.secondCountableTopology

variable [T2Space S]

theorem isClosed_extendedPlaneStabilizer : IsClosed (K₀ : Set G₀) :=
  isClosed_eq (continuous_pairingIsometry_eval S _ (planeLevelVector (θ.baseChange S)
    ((1:S) ⊗ₜ[ℚ] b))) continuous_const

variable [LocallyCompactSpace S]

theorem planeIsometriesOver_locallyCompact : LocallyCompactSpace G₀ :=
  pairingIsometry_locallyCompactSpace S _ (IsModuleTopology.continuous_bilinear_of_finite_left
    (extendedFrameBilinear (θ.baseChange S) (fun i => (1:S) ⊗ₜ[ℚ] c i)))

theorem planeStabilizer_locallyCompact : LocallyCompactSpace K₀ :=
  let := planeIsometriesOver_locallyCompact θ c S
  (isClosed_extendedPlaneStabilizer θ c b S).isClosedEmbedding_subtypeVal.locallyCompactSpace
end Scalar

local notation "Af" => FiniteAdeles ℚ
local notation "A" => ℝ ⊗[ℚ] D
local notation "F" => Af ⊗[ℚ] D
local notation "G" => adelicPlaneIsometries θ c
local notation "K" => adelicPlaneStabilizer θ c b
local notation "Z" => adelicPlaneSpace ι D
local notation "U" => pairingIsometries ℚ (extendedFramePair θ c)
local notation "j" => planeIsometryDiagonal θ c
local notation "incl" => adelicPlaneInclusion θ c b
local notation "v" => planeVectorDiagonal (planeLevelVector (ι := ι) θ b)
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : IsTopologicalRing A := IsModuleTopology.isTopologicalRing ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
attribute [local instance] planeIsometriesOver_locallyCompact planeStabilizer_locallyCompact
  planeStabilizer_secondCountable

private local instance : BorelSpace G := by infer_instance
private local instance : MeasurableMul₂ G := ContinuousMul.measurableMul₂
private local instance : MeasurableInv G := ContinuousInv.measurableInv

/-- A strict Borel domain for the ambient rational isometry group. -/
def planeIsometryDomain : Set G := fundamentalDomain (j).range (isDiscrete_planeIsometryDiagonal θ c)

theorem planeIsometryDomain_ne_zero (μ : Measure G) [μ.IsHaarMeasure] :
    μ.restrict (planeIsometryDomain θ c) ≠ 0 := by
  have := countable_of_isDiscrete _ (isDiscrete_planeIsometryDiagonal θ c)
  rw [Ne,Measure.restrict_eq_zero]
  exact (isFundamentalDomain _ (isDiscrete_planeIsometryDiagonal θ c) μ).measure_ne_zero (NeZero.ne μ)

omit [Module.Finite ℚ D] in
theorem continuous_adelicPlaneInclusion : Continuous (incl) :=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)

theorem isDiscrete_planeDiagonal : IsDiscrete (planeDiagonal θ c b : Set K) := by
  rw [← comap_planeIsometryDiagonal]
  exact (isDiscrete_planeIsometryDiagonal θ c).preimage
    (continuous_adelicPlaneInclusion θ c b).continuousOn (adelicPlaneInclusion_injective θ c b)

/-- The right action is evaluation of the inverse isometry. -/
def adelicPlaneAction (g : G) : Z ≃ₜ+ Z where
  toAddEquiv := g.1.val.symm.toAddEquiv.prodCongr g.2.val.symm.toAddEquiv
  continuous_toFun := (IsModuleTopology.continuous_of_linearMap g.1.val.symm.toLinearMap).prodMap
    (IsModuleTopology.continuous_of_linearMap g.2.val.symm.toLinearMap)
  continuous_invFun := (IsModuleTopology.continuous_of_linearMap g.1.val.toLinearMap).prodMap
    (IsModuleTopology.continuous_of_linearMap g.2.val.toLinearMap)

theorem continuous_adelicPlaneAction (x : Z) : Continuous fun g : G => adelicPlaneAction θ c g x :=
  (continuous_planeApply θ c x).comp continuous_inv

theorem adelicPlaneAction_mul (g h : G) (x : Z) :
    adelicPlaneAction θ c (g*h) x = adelicPlaneAction θ c h (adelicPlaneAction θ c g x) := rfl

theorem adelicPlaneAction_diagonal (g : U) (x : (ι → D) × D × D) :
    adelicPlaneAction θ c (j g) (planeVectorDiagonal x) = planeVectorDiagonal (g.val.symm x) := by
  change planeApply θ c (j g)⁻¹ (planeVectorDiagonal x) = _
  rw [← map_inv,planeApply_diagonal]
  rfl

/-- Orbit map for the diagonal plane representative of level minus the trace of `b`. -/
def planeProjection (g : G) : Z := adelicPlaneAction θ c g v

theorem mem_adelicPlaneInclusion_range (g : G) : g ∈ (incl).range ↔ planeProjection θ c b g = v := by
  have hfix (S : Type) [CommRing S] [Algebra ℚ S] (y : planeIsometriesOver θ c S) :
      y.val.symm (extendedFrameTensor (k := ℚ) (1:S) (planeLevelVector θ b)) =
        extendedFrameTensor (k := ℚ) (1:S) (planeLevelVector θ b) ↔ y ∈ extendedPlaneStabilizer θ c b S := by
    rw [extendedFrameTensor_planeLevelVector, LinearEquiv.symm_apply_eq, eq_comm]
    rfl
  rw [planeProjection,show adelicPlaneAction θ c g v = (g.1.val.symm (v).1,g.2.val.symm (v).2) from rfl,
    Prod.ext_iff]
  change _ ↔ g.1.val.symm (extendedFrameTensor (k := ℚ) (1:ℝ) (planeLevelVector θ b)) =
      extendedFrameTensor (k := ℚ) (1:ℝ) (planeLevelVector θ b) ∧
    g.2.val.symm (extendedFrameTensor (k := ℚ) (1:Af) (planeLevelVector θ b)) =
      extendedFrameTensor (k := ℚ) (1:Af) (planeLevelVector θ b)
  rw [hfix,hfix]
  exact ⟨by rintro ⟨x,rfl⟩; exact ⟨x.1.property,x.2.property⟩,
    fun h => ⟨(⟨g.1,h.1⟩,⟨g.2,h.2⟩),rfl⟩⟩

theorem map_planeDiagonal : (planeDiagonal θ c b).map (incl) = (planeVectorStabilizer θ c b).map (j) := by
  have hg (g : U) : j g ∈ (incl).range ↔ g ∈ planeVectorStabilizer θ c b := by
    rw [mem_adelicPlaneInclusion_range,planeProjection,adelicPlaneAction_diagonal,
      planeVectorDiagonal_injective.eq_iff,LinearEquiv.symm_apply_eq,eq_comm]
    rfl
  rw [← comap_planeIsometryDiagonal]
  ext y
  constructor
  · rintro ⟨z,⟨g,hg'⟩,rfl⟩
    exact ⟨g,(hg g).mp ⟨z,hg'.symm⟩,hg'⟩
  · rintro ⟨g,hg',rfl⟩
    obtain ⟨z,hz⟩ := (hg g).mpr hg'
    exact ⟨z,⟨g,hz.symm⟩,hz⟩

private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space A := (planeCoefficientCoordinates (D := D) ℝ).symm.t2Space
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology A :=
  (planeCoefficientCoordinates (D := D) ℝ).secondCountableTopology
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
local notation "p" => planeProjection θ c b

/-- One normalized rectangle on a conull orbit determines the product formula. -/
theorem planeOrbitProduct (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (κ : Measure K) [κ.IsHaarMeasure] [κ.IsMulRightInvariant] (ξ : Measure Z) [SFinite ξ]
    (hr : ∀ᵐ x ∂ξ, x ∈ range (p)) (ht : ∀ g, MeasurePreserving (adelicPlaneAction θ c g) ξ ξ)
    (R : Set G) (E : Set K) (W : Set Z) (hR : IsOrbitRectangle (incl) (p) R E W)
    (hRm : MeasurableSet R) (hW : MeasurableSet W) (h0 : μ R ≠ 0) (hf : μ R ≠ ∞)
    (he : κ E * ξ W = μ R) : IsOrbitProduct (incl) μ κ ξ (p) := by
  apply hR.orbitProduct (incl) (p) R E W κ ξ (continuous_adelicPlaneInclusion θ c b).measurable μ
    hRm hW h0 hf he (continuous_adelicPlaneAction θ c _) hr
  · intro z y
    unfold planeProjection
    rw [adelicPlaneAction_mul,(show adelicPlaneAction θ c (incl z) v = v from
      (mem_adelicPlaneInclusion_range θ c b _).mp ⟨z,rfl⟩)]
  · intro y z hyz
    have h : y*z⁻¹ ∈ (incl).range := by
      apply (mem_adelicPlaneInclusion_range θ c b _).mpr
      unfold planeProjection at hyz ⊢
      rw [adelicPlaneAction_mul,hyz,← adelicPlaneAction_mul,mul_inv_cancel]
      rfl
    obtain ⟨a,ha⟩ := h
    exact ⟨a,by rw [ha,inv_mul_cancel_right]⟩
  · exact fun g => ⟨adelicPlaneAction θ c g,ht g,fun y => adelicPlaneAction_mul θ c y g _⟩

/-- Pushforward from a strict rational stabilizer domain separates the
stabilizer mass and the orbit measure. -/
theorem planeProjection_map_restrict (μ : Measure G) (κ : Measure K) [κ.IsHaarMeasure]
    (ξ : Measure Z) [SFinite ξ] (h : IsOrbitProduct (incl) μ κ ξ (p))
    (s : Set G) (hs : MeasurableSet s)
    (hu : ∀ y, ∃! g : (planeVectorStabilizer θ c b).map (j), (g : G) * y ∈ s) :
    (μ.restrict s).map (p) =
      κ (fundamentalDomain _ (isDiscrete_planeDiagonal θ c b)) • ξ := by
  have := countable_of_isDiscrete _ (isDiscrete_planeDiagonal θ c b)
  rw [← map_planeDiagonal] at hu
  exact h.map_restrict (incl) μ κ ξ (p) (continuous_adelicPlaneInclusion θ c b).measurable
    (adelicPlaneInclusion_injective θ c b) _ s hs hu
    (isFundamentalDomain _ (isDiscrete_planeDiagonal θ c b) κ)

end Langlands.Global.WeilSiegel
