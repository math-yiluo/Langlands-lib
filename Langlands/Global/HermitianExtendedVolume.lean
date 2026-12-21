import Langlands.Global.HermitianExtendedUnimodular
import Langlands.Global.LeftCosetSemidirectFiniteVolume

/-! # Finite Haar covolume for isometries after adding a hyperbolic plane -/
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

section Transfer
variable {H K : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [Group K] [TopologicalSpace K] [MeasurableSpace K]

/-- Discreteness and existence of a finite fundamental domain for some Haar
measure. This formulation requires no choice of Haar normalization. -/
def HasFiniteHaarDomain (Γ : Subgroup H) : Prop :=
  IsDiscrete (Γ : Set H) ∧ ∃ μ : Measure H, ∃ v, μ.IsHaarMeasure ∧ HasFiniteDomainMass Γ μ v

variable [IsTopologicalGroup H] [SecondCountableTopology H] [BorelSpace H]
    [LocallyCompactSpace H] [IsTopologicalGroup K] [SecondCountableTopology K] [BorelSpace K]
    [LocallyCompactSpace K] {Γ : Subgroup H}

omit [LocallyCompactSpace H] in
theorem HasFiniteHaarDomain.of_finite (hd : IsDiscrete (Γ : Set H))
    (μ : Measure H) [μ.IsHaarMeasure] (hf : μ (fundamentalDomain Γ hd) < ∞) :
    HasFiniteHaarDomain Γ :=
  ⟨hd,μ,_,inferInstance,hf.ne,_,isFundamentalDomain Γ hd μ,rfl⟩

theorem HasFiniteHaarDomain.of_quotient (hd : IsDiscrete (Γ : Set H))
    [IsFiniteMeasure (haarQuotientMeasure Γ hd)] : HasFiniteHaarDomain Γ :=
  .of_finite hd haar (haar_fundamentalDomain_ne_top Γ hd).lt_top

theorem HasFiniteHaarDomain.of_compact (hd : IsDiscrete (Γ : Set H)) {C : Set H}
    (hc : IsCompact C) (hr : ∀ g, ∃ γ ∈ Γ, γ * g ∈ C) : HasFiniteHaarDomain Γ := by
  have := isFiniteMeasure_haarQuotientMeasure_of_isCompact Γ hd hc hr
  exact .of_quotient hd

theorem HasFiniteHaarDomain.finite (h : HasFiniteHaarDomain Γ) (hd : IsDiscrete (Γ : Set H))
    (μ : Measure H) [μ.IsHaarMeasure] : μ (fundamentalDomain Γ hd) < ∞ := by
  obtain ⟨_,κ,v,hκ,hv⟩ := h
  obtain ⟨s,hs⟩ : ∃ s : NNReal, μ = s • κ := ⟨_,isMulLeftInvariant_eq_smul μ κ⟩
  rw [hs,Measure.smul_apply,hv.mass Γ hd κ]
  exact ENNReal.mul_lt_top (ENNReal.coe_ne_top (r := s)).lt_top hv.1.lt_top

theorem HasFiniteHaarDomain.quotient (h : HasFiniteHaarDomain Γ) (hd : IsDiscrete (Γ : Set H)) :
    IsFiniteMeasure (haarQuotientMeasure Γ hd) := by
  refine ⟨?_⟩
  rw [haarQuotientMeasure,discreteQuotientMeasure,quotientMeasure_univ]
  exact h.finite hd _

omit [LocallyCompactSpace K] in
/-- Transport finite covolume along a topological group isomorphism carrying
the rational subgroup onto the new one. -/
theorem HasFiniteHaarDomain.map (h : HasFiniteHaarDomain Γ) (f : H ≃ₜ* K) {Δ : Subgroup K}
    (he : Γ.map f.toMonoidHom = Δ) : HasFiniteHaarDomain Δ := by
  have hd : IsDiscrete (Δ : Set K) := by
    rw [← he]
    exact h.1.image f.toHomeomorph.isInducing
  have hc := countable_of_isDiscrete Γ h.1
  let E := fundamentalDomain Δ hd
  have hm : MeasurableSet E := measurableSet_fundamentalDomain Δ hd
  have hp : IsFundamentalDomain Γ (f ⁻¹' E) (haar : Measure H) := by
    apply IsFundamentalDomain.mk' (f.continuous.measurable hm).nullMeasurableSet
    intro x
    obtain ⟨δ,hδ,hu⟩ := fundamentalDomain_unique Δ hd (f x)
    obtain ⟨γ,hγ,hg⟩ := show (δ : K) ∈ Γ.map f.toMonoidHom from he.symm ▸ δ.property
    change f γ = δ.val at hg
    refine ⟨⟨γ,hγ⟩,?_,?_⟩
    · change f (γ * x) ∈ E
      rw [map_mul,hg]
      exact hδ
    · intro y hy
      change f (y.val * x) ∈ E at hy
      rw [map_mul] at hy
      have hy' : f y.val ∈ Δ := he ▸ (show f y.val ∈ Γ.map f.toMonoidHom from ⟨_,y.property,rfl⟩)
      exact Subtype.ext (f.injective ((congrArg Subtype.val (hu ⟨_,hy'⟩ hy)).trans hg.symm))
  have := f.isHaarMeasure_map (haar : Measure H)
  apply HasFiniteHaarDomain.of_finite hd ((haar : Measure H).map f)
  change ((haar : Measure H).map f) E < ∞
  rw [Measure.map_apply (show Measurable (fun x => f x) from f.continuous.measurable) hm,
    hp.measure_eq (isFundamentalDomain Γ h.1 _)]
  exact h.finite h.1 _
end Transfer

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

variable [Nonempty ι] [IsSimpleRing D] (hc : ∀ j, θ (c j) = c j) (hu : ∀ j, IsUnit (c j))
    (hθ : θ.IsSecondKind) (hd : ∀ t : D, t ≠ 0 → IsUnit t)
local notation "L" => planeParameter θ

include hc hu hθ hd in
/-- Finiteness propagates from all rational level stabilizers to the
ambient isometry group of the diagonal block plus hyperbolic plane. -/
theorem hasFiniteHaarDomain_plane_of_stabilizers
    (hf : ∀ i, HasFinitePlaneStabilizerVolume θ c (L i)) :
    HasFiniteHaarDomain (planeIsometryDiagonal θ c).range := by
  let e := finBasis ℚ ((ι → D) × D × D)
  let b := finBasis ℚ (rationalLevels θ)
  let dx : Measure (ι → A) := addHaar
  let dw : Measure θ.realSkew := addHaar
  have : dx.IsAddHaarMeasure := inferInstanceAs (addHaar («G» := ι → A)).IsAddHaarMeasure
  have : dw.IsAddHaarMeasure := inferInstanceAs (addHaar («G» := θ.realSkew)).IsAddHaarMeasure
  obtain ⟨dy,hy,ν,h⟩ := exists_normalizedPlaneFamily e θ c b hc dx dw hu hθ hd
  let μ : Measure G := haar
  have : μ.IsHaarMeasure := inferInstanceAs (haar : Measure G).IsHaarMeasure
  have := h.plane_rightInvariant e θ c b hc hu hθ hd hf μ
  let ρ := adelicPlaneFiber θ c dx dw dy ν
  have : ∀ j, IsFiniteMeasureOnCompacts (ρ j) := h.finite_fiber e θ c b hc hu hθ hd
  have : ∀ j, SFinite (ρ j) := fun _ => inferInstance
  have ha (j : rationalLevels θ) := (hf j).normalizedHaar θ c μ _ (ρ j)
    (h.adelic_ne_zero e θ c b hθ hd j) (h.ae_adelicPlaneOrbit e θ c b hc hu hθ hd j)
    (h.measurePreserving e θ c b hc hu hθ hd j)
  let κ := fun j => (ha j).choose
  have : ∀ j, (κ j).IsHaarMeasure := fun j => (ha j).choose_spec.1
  exact .of_finite (isDiscrete_planeIsometryDiagonal θ c) μ
    (planeVolume_finite_of_stabilizers θ c hc hu hd μ κ ρ
      (fun j => (ha j).choose_spec.2.1) (fun j => (ha j).choose_spec.2.2.1)).2

end Langlands.Global.WeilSiegel
