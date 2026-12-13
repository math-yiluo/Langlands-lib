import Langlands.Global.HermitianFrameDiscrepancy

/-! # Measure on the real unit chart of a Hermitian fiber -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩

variable (a : rationalLevels σ)
local notation "P" => (A × σ.realSkew × Aˣ)

/-- Parametrization of the real fiber where the middle entry is invertible. -/
def frameChart (i : rationalLevels σ) (p : P) : X :=
  (p.1, p.2.2, (σ.baseChange ℝ).hyperbolicLast (realLineValue σ a) (realLevel σ i)
    p.1 p.2.2 p.2.1)

theorem continuous_frameChart (i : rationalLevels σ) : Continuous (frameChart σ a i) := by
  have hi := (σ.baseChange ℝ).linear.continuous_of_finiteDimensional
  have hinv : Continuous (fun y : Aˣ => (↑((σ.baseChange ℝ).units y)⁻¹ : A)) := by
    simp only [← AlgebraInvolution.units_inv, AlgebraInvolution.units_val]
    exact hi.comp (Units.continuous_val.comp continuous_inv)
  have hq := (realLineValue_smooth σ a).continuous
  unfold frameChart AlgebraInvolution.hyperbolicLast
  exact continuous_fst.prodMk ((Units.continuous_val.comp continuous_snd.snd).prodMk
    ((hinv.comp continuous_snd.snd).mul (by fun_prop)))

omit [Module.Finite ℚ B] in
theorem realFrameValue_frameChart (i : rationalLevels σ) (p : P) :
    realFrameValue σ a (frameChart σ a i p) = realLevel σ i :=
  ((σ.baseChange ℝ).hyperbolicValue_skew_last (realLineValue σ a) (realLevel σ i)
    (realLevel_symmetric σ i) p.1 (realLineValue_symmetric σ a p.1) p.2.2 p.2.1 p.2.1.property).1

/-- Compactness inside the chart controls all three parameters. -/
theorem isCompact_preimage_frameChart (i : rationalLevels σ) {K : Set X}
    (hK : IsCompact K) (hunit : ∀ p ∈ K, IsUnit p.2.1) :
    IsCompact (frameChart σ a i ⁻¹' K) := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let w : X → σ.realSkew := fun p => ⟨(σ.baseChange ℝ).hyperbolicSkew p.2.1 p.2.2,
    (σ.baseChange ℝ).apply_hyperbolicSkew _ _⟩
  have hw : Continuous w := by
    have hi : Continuous (σ.baseChange ℝ) := (σ.baseChange ℝ).linear.continuous_of_finiteDimensional
    unfold w AlgebraInvolution.hyperbolicSkew
    fun_prop
  have hu : IsCompact ((Units.val : Aˣ → A) ⁻¹' ((fun p : X => p.2.1) '' K)) := by
    refine Units.isOpenEmbedding_val.isInducing.isCompact_preimage' (hK.image continuous_snd.fst) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hunit p hp
  apply ((hK.image continuous_fst).prod ((hK.image hw).prod hu)).of_isClosed_subset
    (hK.isClosed.preimage (continuous_frameChart σ a i))
  intro p hp
  refine ⟨⟨frameChart σ a i p, hp, rfl⟩, ⟨frameChart σ a i p, hp, ?_⟩,
    frameChart σ a i p, hp, rfl⟩
  exact Subtype.ext ((σ.baseChange ℝ).hyperbolicValue_skew_last (realLineValue σ a)
    (realLevel σ i) (realLevel_symmetric σ i) p.1 (realLineValue_symmetric σ a p.1)
    p.2.2 p.2.1 p.2.1.property).2

variable (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)

/-- Pushforward of the three coordinate measures at a fixed level. -/
def frameMeasure (i : rationalLevels σ) : Measure X :=
  (dx.prod (dw.prod dy)).map (frameChart σ a i)

theorem ae_frameMeasure (i : rationalLevels σ) :
    ∀ᵐ p ∂frameMeasure σ a dx dw dy i, realFrameValue σ a p = realLevel σ i ∧ IsUnit p.2.1 := by
  apply ae_map_iff ((continuous_frameChart σ a i).measurable.aemeasurable) _ |>.mpr
  · exact Filter.Eventually.of_forall fun p => ⟨realFrameValue_frameChart σ a i p, p.2.2.isUnit⟩
  · let : CompleteSpace A := FiniteDimensional.complete ℝ A
    exact (isClosed_eq (realFrameValue_smooth σ a).continuous continuous_const).measurableSet.inter
      (Units.isOpenEmbedding_val.isOpen_range.preimage continuous_snd.fst).measurableSet

private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  exact Units.isOpenEmbedding_val.locallyCompactSpace

variable [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

theorem integral_frameMeasure (i : rationalLevels σ) {φ : X → ℂ}
    (hφ : Integrable φ (frameMeasure σ a dx dw dy i)) :
    ∫ p, φ p ∂frameMeasure σ a dx dw dy i = frameIntegral σ a dx dw dy i φ := by
  have hm := (continuous_frameChart σ a i).measurable.aemeasurable (μ := dx.prod (dw.prod dy))
  have hi := hφ.comp_aemeasurable hm
  rw [frameMeasure, integral_map hm hφ.aestronglyMeasurable]
  refine (integral_prod _ hi).trans ?_
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  exact integral_prod _ hx

/-- Tests compactly supported inside the patch are integrable on each chart. -/
theorem integrable_frameMeasure (i : rationalLevels σ) {φ : X → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hu : ∀ p ∈ tsupport φ, IsUnit p.2.1) :
    Integrable φ (frameMeasure σ a dx dw dy i) := by
  have hm := continuous_frameChart σ a i
  apply (integrable_map_measure hφ.aestronglyMeasurable hm.measurable.aemeasurable).mpr
  apply (hφ.comp hm).integrable_of_hasCompactSupport
  apply (isCompact_preimage_frameChart σ a i hc hu).of_isClosed_subset isClosed_closure
  exact closure_minimal (fun p hp => subset_tsupport φ hp) (isClosed_closure.preimage hm)

end Langlands.Global.WeilSiegel
