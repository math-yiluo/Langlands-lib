import Langlands.Global.HermitianPlaneInversion

/-! # Adelic Fourier transforms in the polar dual basis -/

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
open scoped ENNReal
open Langlands.Automorphic.CuspidalWhittaker

variable {d : ℕ}
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowQuotient ℚ d) := borel _
private local instance : BorelSpace (RowQuotient ℚ d) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ d) :=
  inferInstanceAs (T2Space (Fin 1 → Fin d → AdeleQuotient ℚ))
private local instance : MeasurableSpace (RowVector ℚ d) := borel _
private local instance : BorelSpace (RowVector ℚ d) := ⟨rfl⟩

/-- Periodizing the norm on the compact row quotient proves integrability. -/
theorem integrable_of_continuous_rowDominated {f : RowVector ℚ d → ℂ}
    (hf : Continuous f) (hd : IsRowDominated ℚ d f) : Integrable f (rectangleMeasure ℚ 1 d) := by
  let g := fun x => (‖f x‖ : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp hf.norm
  have hd' : IsRowDominated ℚ d g := by
    obtain ⟨a,ha,hs,hn⟩ := hd
    refine ⟨a,ha,fun x hx => hs x (by intro h; exact hx (by simp [g,h])),fun n => ?_⟩
    obtain ⟨C,hC⟩ := hn n
    exact ⟨C,fun x => by simpa [g] using hC x⟩
  let p := quotientPeriodization ℚ d g hg hd'
  have := matrixQuotientHaar_isAddHaarMeasure ℚ 1 d
  have hi : Integrable p (matrixQuotientHaar ℚ 1 d) :=
    p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hf.aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_eq_lintegral_periodization ℚ d (fun x => ‖f x‖ₑ) hf.measurable.enorm.aemeasurable
    (fun y => ‖p y‖ₑ) _ p.continuous.measurable.enorm.aemeasurable]
  · exact hi.hasFiniteIntegral
  intro x
  unfold p
  rw [quotientPeriodization_mk,periodization,← (ratRowEquiv ℚ d).tsum_eq]
  change (∑' C, ‖f (ratRow ℚ d C + x)‖ₑ) = ‖∑' C, (‖f (ratRow ℚ d C + x)‖ : ℂ)‖ₑ
  rw [← Complex.ofReal_tsum,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg (fun i => norm_nonneg _)),
    ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg _) (summable_norm_periodization ℚ d hd x)]
  simp only [ofReal_norm]

variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    (e : Basis (Fin d) ℚ ((ι → D) × D × D))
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
private local instance : LocallyCompactSpace A :=
  (planeCoefficientCoordinates (D := D) ℝ).isClosedEmbedding.locallyCompactSpace
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace

variable [IsSimpleRing D] (θ : AlgebraInvolution ℚ D) (c : ι → D)
  (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
local notation "P" => adelicPlanePairing θ c
local notation "T" => phaseFourier (planeHaar e) P

/-- The basis whose coordinate functionals pair with the original basis. -/
def planeDualBasis : Basis (Fin d) ℚ ((ι → D) × D × D) :=
  e.dualBasis.map (planePolarEquiv θ c hc hu).symm
local notation "E" => planeDualBasis e θ c hc hu

theorem planeDualBasis_pair (i j : Fin d) :
    planePolar θ c (e i) (E j) = if j = i then 1 else 0 := by
  rw [planePolar_swap,← planeDualCoordinates_apply θ c e hc hu,planeDualCoordinates,planeDualBasis,
    Basis.map_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,Basis.equivFun_self]

section Extension
variable (S : Type) [CommRing S] [Algebra ℚ S]
local notation "Q" => planePolar (θ.baseChange S) (fun i => (1:S) ⊗ₜ[ℚ] c i)

theorem planePolar_dual (x y : planeSpaceOver ι D S) :
    Q x y = ∑ i, (planeBasisOver e S).equivFun x i * (planeBasisOver E S).equivFun y i := by
  rw [planePolar_swap]
  conv_lhs => rw [← (planeBasisOver e S).sum_repr x,_root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,planeBasisOver_apply,Basis.equivFun_apply,smul_eq_mul,
    planePolar_coordinates θ c E S]
  simp [planeDualBasis_pair]
end Extension

theorem adelicPlanePairing_dual (x y : Z) :
    (P x y : ℂ) = standardCharacter ℚ (∑ i, planeRow e x 0 i * planeRow E y 0 i) := by
  let z := fun i => ((planeBasisOver e ℝ).equivFun x.1 i, (planeBasisOver e Af).equivFun x.2 i) *
    ((planeBasisOver E ℝ).equivFun y.1 i, (planeBasisOver E Af).equivFun y.2 i)
  have he : ∑ i, planeRow e x 0 i * planeRow E y 0 i = joinAdele (∑ i, z i) := by
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun i _ => (joinAdele_mul _ _).symm
  rw [he,show (∑ i, z i) = ((∑ i, z i).1,(∑ i, z i).2) from rfl,joinAdele_character]
  unfold adelicPlanePairing
  rw [planePolar_dual e θ c hc hu ℝ,planePolar_dual e θ c hc hu Af]
  simp only [Prod.fst_sum,Prod.snd_sum,z,Prod.fst_mul,Prod.snd_mul]

theorem planeRowTest_dual_fourier (f : Z → ℂ) :
    planeRowTest E (T f) = fourierTransform ℚ d (standardCharacter ℚ) (planeRowTest e f) := by
  funext w
  obtain ⟨y,rfl⟩ := (planeRow E).surjective w
  rw [planeRowTest,Function.comp_apply,ContinuousAddEquiv.symm_apply_apply]
  unfold fourierTransform phaseFourier
  have he : MeasurableEmbedding (planeRow e) := (planeRow e).toHomeomorph.isClosedEmbedding.measurableEmbedding
  rw [← (measurePreserving_planeRow e).integral_comp he]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [planeRowTest,Function.comp_apply,ContinuousAddEquiv.symm_apply_apply,adelicPlanePairing_dual e θ c hc hu]

theorem planeFourier_isPlaneRowTest (f : Z → ℂ) (hf : planeRowTest e f ∈ schwartzBruhat ℚ d) :
    IsPlaneRowTest E (T f) := by
  have h := fourierTransform_properties ℚ d _ standardCharacter_standard hf
  rw [← planeRowTest_dual_fourier e θ c hc hu f] at h
  refine ⟨?_,(integrable_planeRowTest_iff E _).mp (integrable_of_continuous_rowDominated h.1 h.2),h.2⟩
  simpa only [planeRowTest, Function.comp_def, ContinuousAddEquiv.symm_apply_apply] using
    h.1.comp (show Continuous (planeRow E) from (planeRow E).continuous)

include hc hu in
theorem planeFourier_properties (f : Z → ℂ) (hf : planeRowTest e f ∈ schwartzBruhat ℚ d) :
    Integrable (T f) (planeHaar e) ∧
      ∀ y : Z, Summable fun γ : planeVectorLattice ι D => ‖T f (y + γ)‖ := by
  have h := planeFourier_isPlaneRowTest e θ c hc hu f hf
  refine ⟨?_,summable_planeVectorLattice_add E _ h.2.2⟩
  conv_rhs => rw [isAddLeftInvariant_eq_smul (planeHaar e) (planeHaar E)]
  exact h.2.1.smul_measure_nnreal

open scoped ComplexConjugate

include hc hu in
theorem planeFourier_inversion_of_schwartzBruhat (f : Z → ℂ)
    (hf : planeRowTest e f ∈ schwartzBruhat ℚ d) (x : Z) :
    (∫ y, T f y * conj (P x y : ℂ) ∂planeHaar e) = f x := by
  obtain ⟨hi,hs⟩ := planeFourier_properties e θ c hc hu f hf
  exact planeFourier_inversion e θ c hc hu f (isPlaneRowTest_of_schwartzBruhat e f hf) hi hs x

end Langlands.Global.WeilSiegel
