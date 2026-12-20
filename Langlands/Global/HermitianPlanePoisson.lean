import Langlands.Global.HermitianPlanePolar
import Langlands.Global.HermitianFramePoisson

/-! # Additive measure and Poisson summation for a diagonal block with a hyperbolic plane -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D

private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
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
private local instance : IsTopologicalRing A := IsModuleTopology.isTopologicalRing ℝ A
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowVector ℚ d) := borel _
private local instance : BorelSpace (RowVector ℚ d) := ⟨rfl⟩

/-- The additive Haar measure normalized by row coordinates. -/
def planeHaar : Measure Z := (rectangleMeasure ℚ 1 d).map (planeRow e).symm

instance planeHaar_isAddHaarMeasure : (planeHaar e).IsAddHaarMeasure :=
  (planeRow e).symm.isAddHaarMeasure_map (rectangleMeasure ℚ 1 d)

theorem measurePreserving_planeRow :
    MeasurePreserving (planeRow e) (planeHaar e) (rectangleMeasure ℚ 1 d) := by
  have h : MeasurePreserving (planeRow e).symm (rectangleMeasure ℚ 1 d) (planeHaar e) :=
    ⟨(planeRow e).symm.continuous.measurable, rfl⟩
  exact h.symm (planeRow e).symm.toHomeomorph.toMeasurableEquiv

/-- The pullback of the row fundamental domain. -/
def planeDomain : Set Z := planeRow e ⁻¹' rowDomain ℚ d

theorem isAddFundamentalDomain_planeDomain :
    IsAddFundamentalDomain (planeVectorLattice ι D) (planeDomain e) (planeHaar e) := by
  let E := (planeRowIndex e).trans (ratRowEquiv ℚ d)
  refine (isAddFundamentalDomain_rowDomain ℚ d (rectangleMeasure ℚ 1 d)).preimage_of_equiv
    (measurePreserving_planeRow e).quasiMeasurePreserving E.symm.bijective ?_
  intro γ x
  change planeRow e ((E.symm γ : Z) + x) = (γ : RowVector ℚ d) + planeRow e x
  rw [map_add, planeRow_lattice]
  change (E (E.symm γ) : RowVector ℚ d) + _ = _
  rw [E.apply_symm_apply]

theorem planeHaar_planeDomain : planeHaar e (planeDomain e) = 1 :=
  ((measurePreserving_planeRow e).measure_preimage (measurableSet_rowDomain ℚ d).nullMeasurableSet).trans
    (rectangleMeasure_rowDomain ℚ d)

/-- A test function expressed in row coordinates. -/
def planeRowTest (f : Z → ℂ) : RowVector ℚ d → ℂ := f ∘ (planeRow e).symm

omit [Module.Finite ℚ D] in
theorem planeRowTest_lattice (f : Z → ℂ) (γ : planeVectorLattice ι D) :
    planeRowTest e f (ratRow ℚ d (planeRowIndex e γ)) = f γ := by
  rw [← planeRow_lattice, planeRowTest, Function.comp_apply, ContinuousAddEquiv.symm_apply_apply]

theorem integrable_planeRowTest_iff (f : Z → ℂ) :
    Integrable (planeRowTest e f) (rectangleMeasure ℚ 1 d) ↔ Integrable f (planeHaar e) := by
  have h : MeasurePreserving (planeRow e).symm (rectangleMeasure ℚ 1 d) (planeHaar e) :=
    ⟨(planeRow e).symm.continuous.measurable, rfl⟩
  exact h.integrable_comp_emb (planeRow e).symm.toHomeomorph.isClosedEmbedding.measurableEmbedding

omit [Module.Finite ℚ D] in
theorem summable_planeVectorLattice_add (f : Z → ℂ) (hf : IsRowDominated ℚ d (planeRowTest e f))
    (x : Z) : Summable fun γ : planeVectorLattice ι D => ‖f (x + γ)‖ := by
  have h := summable_norm_periodization ℚ d hf (planeRow e x)
  refine ((planeRowIndex e).summable_iff.mpr h).congr fun γ => ?_
  change ‖planeRowTest e f (ratRow ℚ d (planeRowIndex e γ) + planeRow e x)‖ = _
  rw [← planeRow_lattice, ← map_add, planeRowTest, Function.comp_apply,
    ContinuousAddEquiv.symm_apply_apply, add_comm]

omit [Module.Finite ℚ D] in
theorem summable_planeVectorLattice (f : Z → ℂ) (hf : planeRowTest e f ∈ schwartzBruhat ℚ d) :
    Summable fun γ : planeVectorLattice ι D => ‖f γ‖ := by
  simpa only [zero_add] using summable_planeVectorLattice_add e f (schwartzBruhat_properties ℚ d hf).2.2 0

variable [IsSimpleRing D] (θ : AlgebraInvolution ℚ D) (c : ι → D)
  (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))

/-- Polar dual coordinates index the same lattice in frequency space. -/
def planeFrequencyIndex : planeVectorLattice ι D ≃ RatRow ℚ d :=
  (planeVectorLatticeEquiv.symm.toEquiv.trans (planeDualCoordinates θ c e hc hu).toEquiv).trans (rationalRow d)

theorem planeRowTest_fourier (f : Z → ℂ) (γ : planeVectorLattice ι D) :
    fourierTransform ℚ d (standardCharacter ℚ) (planeRowTest e f) (ratRow ℚ d (planeFrequencyIndex e θ c hc hu γ)) =
      phaseFourier (planeHaar e) (adelicPlanePairing θ c) f γ := by
  obtain ⟨y, rfl⟩ := planeVectorLatticeEquiv.surjective γ
  unfold fourierTransform phaseFourier
  have he : MeasurableEmbedding (planeRow e) := (planeRow e).toHomeomorph.isClosedEmbedding.measurableEmbedding
  rw [← (measurePreserving_planeRow e).integral_comp he]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change planeRowTest e f (planeRow e x) * pairingCharacter ℚ (standardCharacter ℚ) d
    (planeFrequencyIndex e θ c hc hu (planeVectorLatticeEquiv y)) (planeRow e x) =
      f x * (adelicPlanePairing θ c x (planeVectorDiagonal y) : ℂ)
  rw [planeRowTest, Function.comp_apply, ContinuousAddEquiv.symm_apply_apply,
    planeRow_pairing θ c e hc hu]
  simp [planeFrequencyIndex]

include hc hu in
theorem hasSum_planePoisson (f : Z → ℂ) (hf : planeRowTest e f ∈ schwartzBruhat ℚ d) :
    HasSum (fun γ : planeVectorLattice ι D => phaseFourier (planeHaar e) (adelicPlanePairing θ c) f γ)
      (∑' γ : planeVectorLattice ι D, f γ) := by
  have h := hasSum_poisson ℚ d (standardCharacter ℚ) standardCharacter_standard hf
  rw [← (planeRowIndex e).tsum_eq (fun C => planeRowTest e f (ratRow ℚ d C))] at h
  simp only [planeRowTest_lattice] at h
  exact ((planeFrequencyIndex e θ c hc hu).hasSum_iff.mpr h).congr_fun
    (fun γ => (planeRowTest_fourier e θ c hc hu f γ).symm)

end Langlands.Global.WeilSiegel
