import Langlands.Global.HermitianFrameRow
import Langlands.Global.HermitianFrameFourier

/-! # The normalized additive measure and Poisson summation on Hermitian triples -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "V" => (B × B × B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : SecondCountableTopology Bf := by
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  let h : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
    ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
      IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩
  exact h.secondCountableTopology
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowVector ℚ d) := borel _
private local instance : BorelSpace (RowVector ℚ d) := ⟨rfl⟩

/-- The additive Haar measure normalized by row coordinates. -/
def frameHaar : Measure Z := (rectangleMeasure ℚ 1 d).map (frameRow b).symm

instance frameHaar_isAddHaarMeasure : (frameHaar b).IsAddHaarMeasure :=
  (frameRow b).symm.isAddHaarMeasure_map (rectangleMeasure ℚ 1 d)

theorem measurePreserving_frameRow :
    MeasurePreserving (frameRow b) (frameHaar b) (rectangleMeasure ℚ 1 d) := by
  have h : MeasurePreserving (frameRow b).symm (rectangleMeasure ℚ 1 d) (frameHaar b) :=
    ⟨(frameRow b).symm.continuous.measurable, rfl⟩
  exact h.symm (frameRow b).symm.toHomeomorph.toMeasurableEquiv

/-- Lattice points indexed by rational rows in the given basis. -/
def frameRowIndex : frameLattice B ≃ RatRow ℚ d :=
  (frameLatticeEquiv.symm.toEquiv.trans b.equivFun.toEquiv).trans (rationalRow d)

omit [Module.Finite ℚ B] in
theorem frameRow_lattice (γ : frameLattice B) :
    frameRow b γ = ratRow ℚ d (frameRowIndex b γ) := by
  obtain ⟨x, rfl⟩ := frameLatticeEquiv.surjective γ
  rw [frameLatticeEquiv_apply, frameRow_diagonal]
  simp [frameRowIndex]

/-- The pullback of the row fundamental domain. -/
def frameDomain : Set Z := frameRow b ⁻¹' rowDomain ℚ d

theorem isAddFundamentalDomain_frameDomain :
    IsAddFundamentalDomain (frameLattice B) (frameDomain b) (frameHaar b) := by
  let E := (frameRowIndex b).trans (ratRowEquiv ℚ d)
  refine (isAddFundamentalDomain_rowDomain ℚ d (rectangleMeasure ℚ 1 d)).preimage_of_equiv
    (measurePreserving_frameRow b).quasiMeasurePreserving E.symm.bijective ?_
  intro γ x
  change frameRow b ((E.symm γ : Z) + x) = (γ : RowVector ℚ d) + frameRow b x
  rw [map_add, frameRow_lattice]
  change (E (E.symm γ) : RowVector ℚ d) + _ = _
  rw [E.apply_symm_apply]

theorem frameHaar_frameDomain : frameHaar b (frameDomain b) = 1 :=
  ((measurePreserving_frameRow b).measure_preimage (measurableSet_rowDomain ℚ d).nullMeasurableSet).trans
    (rectangleMeasure_rowDomain ℚ d)

/-- A test function expressed in row coordinates. -/
def frameRowTest (f : Z → ℂ) : RowVector ℚ d → ℂ := f ∘ (frameRow b).symm

omit [Module.Finite ℚ B] in
theorem frameRowTest_lattice (f : Z → ℂ) (γ : frameLattice B) :
    frameRowTest b f (ratRow ℚ d (frameRowIndex b γ)) = f γ := by
  rw [← frameRow_lattice, frameRowTest, Function.comp_apply, ContinuousAddEquiv.symm_apply_apply]

theorem integrable_frameRowTest_iff (f : Z → ℂ) :
    Integrable (frameRowTest b f) (rectangleMeasure ℚ 1 d) ↔ Integrable f (frameHaar b) := by
  have h : MeasurePreserving (frameRow b).symm (rectangleMeasure ℚ 1 d) (frameHaar b) :=
    ⟨(frameRow b).symm.continuous.measurable, rfl⟩
  exact h.integrable_comp_emb (frameRow b).symm.toHomeomorph.isClosedEmbedding.measurableEmbedding

omit [Module.Finite ℚ B] in
theorem summable_frameLattice_add (f : Z → ℂ) (hf : IsRowDominated ℚ d (frameRowTest b f))
    (x : Z) : Summable fun γ : frameLattice B => ‖f (x + γ)‖ := by
  have h := summable_norm_periodization ℚ d hf (frameRow b x)
  refine ((frameRowIndex b).summable_iff.mpr h).congr fun γ => ?_
  change ‖frameRowTest b f (ratRow ℚ d (frameRowIndex b γ) + frameRow b x)‖ = _
  rw [← frameRow_lattice, ← map_add, frameRowTest, Function.comp_apply,
    ContinuousAddEquiv.symm_apply_apply, add_comm]

omit [Module.Finite ℚ B] in
theorem summable_frameLattice (f : Z → ℂ) (hf : frameRowTest b f ∈ schwartzBruhat ℚ d) :
    Summable fun γ : frameLattice B => ‖f γ‖ := by
  simpa only [zero_add] using summable_frameLattice_add b f (schwartzBruhat_properties ℚ d hf).2.2 0

variable [IsSimpleRing B] (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ) (ha : IsUnit (a : B))

/-- Polar dual coordinates index the same lattice in frequency space. -/
def frameFrequencyIndex : frameLattice B ≃ RatRow ℚ d :=
  (frameLatticeEquiv.symm.toEquiv.trans (frameDualCoordinates b σ a ha).toEquiv).trans (rationalRow d)

theorem frameRowTest_fourier (f : Z → ℂ) (γ : frameLattice B) :
    fourierTransform ℚ d (standardCharacter ℚ) (frameRowTest b f) (ratRow ℚ d (frameFrequencyIndex b σ a ha γ)) =
      phaseFourier (frameHaar b) (adelicFramePairing σ a) f γ := by
  obtain ⟨y, rfl⟩ := frameLatticeEquiv.surjective γ
  unfold fourierTransform phaseFourier
  have he : MeasurableEmbedding (frameRow b) := (frameRow b).toHomeomorph.isClosedEmbedding.measurableEmbedding
  rw [← (measurePreserving_frameRow b).integral_comp he]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change frameRowTest b f (frameRow b x) * pairingCharacter ℚ (standardCharacter ℚ) d
    (frameFrequencyIndex b σ a ha (frameLatticeEquiv y)) (frameRow b x) =
      f x * (adelicFramePairing σ a x (frameDiagonal y) : ℂ)
  rw [frameRowTest, Function.comp_apply, ContinuousAddEquiv.symm_apply_apply,
    frameRow_pairing b σ a ha]
  simp [frameFrequencyIndex]

include ha in
theorem hasSum_framePoisson (f : Z → ℂ) (hf : frameRowTest b f ∈ schwartzBruhat ℚ d) :
    HasSum (fun γ : frameLattice B => phaseFourier (frameHaar b) (adelicFramePairing σ a) f γ)
      (∑' γ : frameLattice B, f γ) := by
  have h := hasSum_poisson ℚ d (standardCharacter ℚ) standardCharacter_standard hf
  rw [← (frameRowIndex b).tsum_eq (fun C => frameRowTest b f (ratRow ℚ d C))] at h
  simp only [frameRowTest_lattice] at h
  exact ((frameFrequencyIndex b σ a ha).hasSum_iff.mpr h).congr_fun
    (fun γ => (frameRowTest_fourier b σ a ha f γ).symm)

end Langlands.Global.WeilSiegel
