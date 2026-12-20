import Langlands.Global.HermitianPlaneHaar

/-! # Finiteness of the extended isometry quotient from stabilizer masses -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module MeasureTheory MeasureTheory.Measure Set
open scoped TensorProduct Classical ENNReal Pointwise
namespace Langlands.Global.WeilSiegel
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D]
    (θ : AlgebraInvolution ℚ D) (c : ι → D)
open LeftCosetSpace

section Scalar
variable (S : Type) [CommRing S] [Algebra ℚ S]
local notation "E" => S ⊗[ℚ] D

/-- The extended Hermitian value after scalar extension. -/
def planeValueOver (x : planeSpaceOver ι D S) : E :=
  extendedFramePair (θ.baseChange S) (fun i => (1:S) ⊗ₜ[ℚ] c i) x x

theorem planeValueOver_diagonal (x : (ι → D) × D × D) :
    planeValueOver θ c S (extendedFrameTensor (k := ℚ) (1:S) x) =
      (1:S) ⊗ₜ[ℚ] extendedFramePair θ c x x := by
  rw [planeValueOver,extendedFramePair_tmul,one_mul]

theorem continuous_planeValueOver [TopologicalSpace S] [IsTopologicalRing S]
    [TopologicalSpace (S ⊗[ℚ] D)] [IsModuleTopology S (S ⊗[ℚ] D)] [Module.Finite ℚ D] :
    Continuous (planeValueOver θ c S) := by
  have h := IsModuleTopology.continuous_bilinear_of_finite_left
    (extendedFrameBilinear (θ.baseChange S) (fun i => (1:S) ⊗ₜ[ℚ] c i))
  exact h.comp (continuous_id.prodMk continuous_id)

private theorem planeStabilizer_topGroup [Module.Finite ℚ D] [TopologicalSpace S] [IsTopologicalRing S] (b : D) :
    IsTopologicalGroup (extendedPlaneStabilizer θ c b S) := by
  let : IsTopologicalGroup (planeIsometriesOver θ c S) := pairingIsometryTopologicalGroup S _
  infer_instance
end Scalar

local notation "G" => adelicPlaneIsometries θ c
local notation "Λ" => planeVectorLattice ι D
local notation "T" => adelicPlaneAction θ c
variable [Module.Finite ℚ D]
local notation "Af" => FiniteAdeles ℚ
local notation "A" => ℝ ⊗[ℚ] D
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
local notation "sd" => planeIsometryDomain θ c
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : IsTopologicalRing A := IsModuleTopology.isTopologicalRing ℝ A
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
attribute [local instance] planeIsometriesOver_locallyCompact planeStabilizer_locallyCompact
  planeStabilizer_secondCountable
private local instance : SecondCountableTopology G := by infer_instance
private local instance : BorelSpace G := by infer_instance
private local instance : MeasurableMul₂ G := ContinuousMul.measurableMul₂
private local instance : MeasurableInv G := ContinuousInv.measurableInv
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

/-- Rational values compatible with both projections of a set. -/
def planeCompactLevels (C : Set Z) : Set (rationalLevels θ) :=
  {i | realLevel θ i ∈ planeValueOver θ c ℝ '' (Prod.fst '' C) ∧
    finiteLevel θ i ∈ planeValueOver θ c Af '' (Prod.snd '' C)}

theorem finite_planeCompactLevels {C : Set Z} (hC : IsCompact C) :
    (planeCompactLevels θ c C).Finite := by
  have hr := (hC.image continuous_fst).image (continuous_planeValueOver θ c ℝ)
  have hf := (hC.image continuous_snd).image (continuous_planeValueOver θ c Af)
  exact (finite_rational_levels hr hf).preimage
    (Subtype.val_injective (p := fun t : D => t ∈ rationalLevels θ)).injOn

variable [IsSimpleRing D] (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (hd : ∀ t : D, t ≠ 0 → IsUnit t) (μ : Measure (adelicPlaneIsometries θ c)) [μ.IsHaarMeasure]

theorem planeProjection_level (i : rationalLevels θ) (g : G) :
    let x := planeProjection θ c (planeParameter θ i) g
    planeValueOver θ c ℝ x.1 = realLevel θ i ∧ planeValueOver θ c Af x.2 = finiteLevel θ i := by
  let v := planeLevelVector (ι := ι) θ (planeParameter θ i)
  let z := planeVectorDiagonal v
  have hv : extendedFramePair θ c v v = (i:D) := (planeRepresentative_mem θ c i).2
  constructor
  · refine ((g.1⁻¹).property z.1 z.1).trans ?_
    exact (planeValueOver_diagonal θ c ℝ v).trans (congrArg (fun a => (1:ℝ) ⊗ₜ[ℚ] a) hv)
  · refine ((g.2⁻¹).property z.2 z.2).trans ?_
    exact (planeValueOver_diagonal θ c Af v).trans (congrArg (fun a => (1:Af) ⊗ₜ[ℚ] a) hv)

theorem planeIsometryDomain_le_theta {C : Set Z} (hC : MeasurableSet C)
    (hh : ∀ g : G, ∃ γ : Λ, γ ≠ 0 ∧ T g γ ∈ C) :
    μ (sd) ≤ planeThetaMeasure θ c μ C := by
  let : LocallyCompactSpace G := by infer_instance
  let : SigmaCompactSpace G := by infer_instance
  have : SFinite μ := by infer_instance
  let : Countable D := (finBasis ℚ D).equivFun.injective.countable
  let Y := {γ : Λ // γ ≠ 0}
  let E := fun γ : Y => {y : G | T y γ.val ∈ C}
  have he : (⋃ γ, E γ) = univ := by
    apply eq_univ_of_forall
    intro g
    obtain ⟨γ,hγ,hg⟩ := hh g
    exact mem_iUnion.mpr ⟨⟨γ,hγ⟩,hg⟩
  have hb := measure_iUnion_le (μ := μ.restrict (sd)) E
  rw [he,Measure.restrict_apply_univ] at hb
  have hm : Measurable (fun p : G × Y => (T p.1).toHomeomorph.toMeasurableEquiv p.2.val) :=
    measurable_from_prod_countable_left fun γ => (continuous_adelicPlaneAction θ c γ.val).measurable
  rw [planeThetaMeasure,puncturedThetaMeasure,Measure.map_apply hm hC,
    Measure.prod_apply_symm (hm hC),lintegral_count]
  exact hb

include hc hu in
theorem planeIsometryDomain_finite_of_theta (h : IsFiniteMeasureOnCompacts (planeThetaMeasure θ c μ)) :
    μ (sd) < ∞ := by
  obtain ⟨C,hC,hh⟩ := exists_compact_plane_hits (finBasis ℚ ((ι → D) × D × D)) θ c hc hu
  exact (planeIsometryDomain_le_theta θ c μ hC.measurableSet hh).trans_lt hC.measure_lt_top

local notation "proj" => fun i => planeProjection θ c (planeParameter θ i)

include hc hu hd in
theorem planeThetaMeasure_finite_of_orbits
    (h : ∀ i : rationalLevels θ, IsFiniteMeasureOnCompacts
      ((μ.restrict (planeOrbitDomain θ c hc hu hd i)).map ((proj) i))) :
    IsFiniteMeasureOnCompacts (planeThetaMeasure θ c μ) := by
  let : Countable D := (finBasis ℚ D).equivFun.injective.countable
  constructor
  intro C hC
  rw [planeThetaMeasure_eq_sum θ c hc hu hd,Measure.sum_apply _ hC.measurableSet,
    tsum_eq_sum (s := (finite_planeCompactLevels θ c hC).toFinset)]
  · exact ENNReal.sum_lt_top.mpr fun i _ => (h i).lt_top_of_isCompact hC
  intro i hi
  have he : (proj) i ⁻¹' C = ∅ := by
    apply eq_empty_of_forall_notMem
    intro g hg
    obtain ⟨hr,hf⟩ := planeProjection_level θ c i g
    apply hi
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨_,⟨_,hg,rfl⟩,hr⟩,⟨_,⟨_,hg,rfl⟩,hf⟩⟩
  have hm : Measurable ((proj) i) := (continuous_adelicPlaneAction θ c _).measurable
  rw [Measure.map_apply hm hC.measurableSet,he,measure_empty]

private local instance (b : D) : IsTopologicalGroup (adelicPlaneStabilizer θ c b) := by
  let : IsTopologicalGroup (extendedPlaneStabilizer θ c b ℝ) := planeStabilizer_topGroup θ c ℝ b
  let : IsTopologicalGroup (extendedPlaneStabilizer θ c b Af) := planeStabilizer_topGroup θ c Af b
  exact Prod.instIsTopologicalGroup

include hc hu hd in
theorem planeVolume_finite_of_stabilizers
    (κ : ∀ l : rationalLevels θ, Measure (adelicPlaneStabilizer θ c (planeParameter θ l)))
    [∀ l, (κ l).IsHaarMeasure]
    (ξ : rationalLevels θ → Measure (adelicPlaneSpace ι D)) [∀ l, SFinite (ξ l)]
    [∀ l, IsFiniteMeasureOnCompacts (ξ l)]
    (hp : ∀ l, IsOrbitProduct (adelicPlaneInclusion θ c (planeParameter θ l)) μ (κ l) (ξ l)
      ((proj) l))
    (hf : ∀ l, κ l (fundamentalDomain _ (isDiscrete_planeDiagonal θ c (planeParameter θ l))) < ∞) :
    IsFiniteMeasureOnCompacts (planeThetaMeasure θ c μ) ∧ μ (sd) < ∞ := by
  have h : IsFiniteMeasureOnCompacts (planeThetaMeasure θ c μ) := by
    apply planeThetaMeasure_finite_of_orbits θ c hc hu hd μ
    intro i
    obtain ⟨hs,ht⟩ := planeOrbitDomain_strict θ c hc hu hd i
    rw [planeProjection_map_restrict θ c _ μ (κ i) (ξ i) (hp i) _ hs ht]
    constructor
    intro C hC
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (hf i) hC.measure_lt_top
  exact ⟨h,planeIsometryDomain_finite_of_theta θ c hc hu μ h⟩

end Langlands.Global.WeilSiegel
