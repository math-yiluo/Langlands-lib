import Langlands.Global.HermitianBoxFourier

/-! # Cutting the middle finite coordinate in a Hermitian phase integral -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

section Orthogonality
variable {E : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [T2Space E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] [SFinite μ] (U : AddSubgroup E)

omit [T2Space E] [SecondCountableTopology E] [SFinite μ] in
private theorem norm_integral_character_subgroup (hU : MeasurableSet (U : Set E))
    (χ : E → Circle) (ha : ∀ x y, χ (x + y) = χ x * χ y) :
    ‖∫ x in U, (χ x : ℂ) ∂μ‖ = (∫ x in U, (χ x : ℂ) ∂μ).re := by
  by_cases h : ∀ x ∈ U, χ x = 1
  · have he : (∫ x in U, (χ x : ℂ) ∂μ) = ∫ _ in U, (1 : ℂ) ∂μ :=
      setIntegral_congr_fun hU fun x hx => by rw [h x hx, Circle.coe_one]
    rw [he,setIntegral_const,Complex.real_smul,mul_one,Complex.norm_real,
      Real.norm_of_nonneg measureReal_nonneg,Complex.ofReal_re]
  push Not at h
  obtain ⟨x,hx,hχ⟩ := h
  have he := integral_add_left_eq_self (μ := μ) ((U : Set E).indicator (fun z => (χ z : ℂ))) x
  have ht (z : E) : (U : Set E).indicator (fun w => (χ w : ℂ)) (x+z) =
      (χ x : ℂ) * (U : Set E).indicator (fun w => (χ w : ℂ)) z := by
    by_cases hz : z ∈ U
    · rw [indicator_of_mem (U.add_mem hx hz),indicator_of_mem hz,ha,Circle.coe_mul]
    · rw [indicator_of_notMem (mt (U.add_mem_cancel_left hx).mp hz),indicator_of_notMem hz,mul_zero]
  simp_rw [ht,integral_const_mul,integral_indicator hU] at he
  have hz : (∫ z in U, (χ z : ℂ) ∂μ) = 0 := by
    by_contra hn
    exact hχ (Circle.coe_injective (mul_right_cancel₀ hn (he.trans (one_mul _).symm)))
  simp [hz]

/-- Integrating an additive character in the second coordinate of a box gives a
nonnegative function of the first, so shrinking the first set decreases the norm. -/
theorem norm_integral_character_cutoff (hU : IsCompact (U : Set E))
    (χ : E → E → Circle) (hc : Continuous fun z : E × E => χ z.1 z.2)
    (ha : ∀ y x z, χ y (x + z) = χ y x * χ y z) {S : Set E} (hs : S ⊆ U) :
    ‖∫ w in S ×ˢ (U : Set E), (χ w.1 w.2 : ℂ) ∂μ.prod μ‖ ≤
      ‖∫ w in (U : Set E) ×ˢ (U : Set E), (χ w.1 w.2 : ℂ) ∂μ.prod μ‖ := by
  have hi : IntegrableOn (fun w : E × E => (χ w.1 w.2 : ℂ))
      ((U : Set E) ×ˢ (U : Set E)) (μ.prod μ) :=
    (continuous_subtype_val.comp hc).continuousOn.integrableOn_compact (hU.prod hU)
  rw [setIntegral_prod _ (hi.mono_set (prod_mono hs (Subset.refl _))), setIntegral_prod _ hi]
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  have hi' := hi.integral_prod_left
  refine le_trans (norm_integral_le_integral_norm _) (le_trans ?_ (Complex.re_le_norm _))
  refine le_trans (setIntegral_mono_set hi'.norm (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ hx => hs hx)) ?_
  simp_rw [norm_integral_character_subgroup μ U hU.measurableSet _ (ha _)]
  exact (integral_re hi').le

end Orthogonality

variable {d : ℕ}
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ)
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ₀" => frameHaar b
local notation "Q" => adelicFramePhase σ a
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
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

local notation "Xf" => (Bf × Bf × Bf)
local notation "X" => (A × A × A)

/-- The inverse phase character restricted to the finite hyperbolic plane. -/
def finitePlaneCharacter (t : symmetricFrequency σ) (y z : Bf) : Circle :=
  (Q t (0, (0,y,z)))⁻¹

omit [Module.Finite ℚ B] in
theorem finitePlaneCharacter_add (t : symmetricFrequency σ) (y x z : Bf) :
    finitePlaneCharacter σ a t y (x + z) = finitePlaneCharacter σ a t y x * finitePlaneCharacter σ a t y z := by
  simp only [finitePlaneCharacter, adelicFramePhase, frameTraceValue, framePair, map_zero,
    zero_mul, mul_zero, zero_add, Prod.fst_zero, Prod.snd_zero, map_add, add_mul, mul_add]
  rw [add_add_add_comm, ← mul_inv, ← splitCharacter_add, add_zero]

omit [Module.Finite ℚ B] in
private theorem phase_split (t : symmetricFrequency σ) (v : X) (x y z : Bf) :
    (Q t (v,(x,y,z)))⁻¹ = (Q t (v,0))⁻¹ * ((Q t (0,(x,0,0)))⁻¹ * finitePlaneCharacter σ a t y z) := by
  simp only [finitePlaneCharacter, adelicFramePhase, frameTraceValue, framePair, Prod.fst_zero,
    Prod.snd_zero, map_zero, zero_mul, mul_zero, zero_add, add_zero]
  rw [← mul_inv, ← mul_inv, ← splitCharacter_add, ← splitCharacter_add]
  simp only [add_zero, zero_add, mul_add, map_add]

set_option maxHeartbeats 850000 in
/-- At every frequency the absolute integral on a compact open lattice box
dominates the one with any measurable restriction of the middle coordinate. -/
theorem norm_framePhaseIntegral_finite_cutoff (U : AddSubgroup Bf) (hU : IsCompact (U : Set Bf))
    {S : Set Bf} (hs : S ⊆ U) (hm : MeasurableSet S) (φ : SchwartzMap X ℂ)
    (t : symmetricFrequency σ) :
    ‖framePhaseIntegral b σ a (compactOpenFrameTest ((U : Set Bf) ×ˢ S ×ˢ (U : Set Bf)) φ) t‖ ≤
    ‖framePhaseIntegral b σ a (compactOpenFrameTest ((U : Set Bf) ×ˢ (U : Set Bf) ×ˢ (U : Set Bf)) φ) t‖ := by
  let ν : Measure Bf := addHaar
  let : ν.IsAddHaarMeasure := inferInstanceAs (addHaar (G := Bf)).IsAddHaarMeasure
  let dx : Measure X := addHaar
  let : dx.IsAddHaarMeasure := inferInstanceAs (addHaar (G := X)).IsAddHaarMeasure
  let ρ := dx.prod (ν.prod (ν.prod ν))
  let : (ν.prod ν).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (ν.prod (ν.prod ν)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : ρ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let F := fun v : X => φ v * (((Q t (v,0))⁻¹ : Circle) : ℂ)
  let G := fun x : Bf => (((Q t (0,(x,0,0)))⁻¹ : Circle) : ℂ)
  let H := fun w : Bf × Bf => (finitePlaneCharacter σ a t w.1 w.2 : ℂ)
  have he (W : Set Bf) (hw : MeasurableSet W) :
      (∫ z, compactOpenFrameTest ((U : Set Bf) ×ˢ W ×ˢ (U : Set Bf)) φ z *
        (((Q t z)⁻¹ : Circle) : ℂ) ∂ρ) = (∫ v, F v ∂dx) *
        ((∫ x in U, G x ∂ν) * ∫ w in W ×ˢ (U : Set Bf), H w ∂ν.prod ν) := by
    rw [← setIntegral_prod_mul, ← integral_indicator (hU.measurableSet.prod (hw.prod hU.measurableSet)),
      ← integral_prod_mul]
    apply integral_congr_ae
    refine ae_of_all _ ?_
    rintro ⟨v,x,y,z⟩
    change compactOpenFrameTest _ φ (v,x,y,z) * _ = F v * _
    rw [phase_split]
    by_cases h : (x,y,z) ∈ (U : Set Bf) ×ˢ W ×ˢ (U : Set Bf)
    · simp only [compactOpenFrameTest, indicator_of_mem (show (v,x,y,z) ∈ Prod.snd ⁻¹'
        ((U : Set Bf) ×ˢ W ×ˢ (U : Set Bf)) from h),indicator_of_mem h, Function.comp_apply,
        F,G,H,Circle.coe_mul,mul_assoc]
    · simp [compactOpenFrameTest,h]
  have hc : Continuous (fun w : Bf × Bf => finitePlaneCharacter σ a t w.1 w.2) :=
    ((continuous_adelicFramePhase σ a t).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id'))).inv
  have hle := norm_integral_character_cutoff ν U hU _ hc (finitePlaneCharacter_add σ a t) hs
  unfold framePhaseIntegral
  rw [isAddLeftInvariant_eq_smul μ₀ ρ,integral_smul_nnreal_measure,integral_smul_nnreal_measure,
    NNReal.smul_def,NNReal.smul_def,norm_smul,norm_smul,he S hm,he _ hU.measurableSet,
    norm_mul,norm_mul,norm_mul,norm_mul]
  gcongr

end Langlands.Global.WeilSiegel
