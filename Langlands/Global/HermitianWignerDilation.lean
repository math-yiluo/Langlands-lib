import Langlands.Global.HermitianWignerBounds
import Langlands.Global.HermitianAdelicDilation

/-! # Dilation of Hermitian Wigner tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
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
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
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

variable (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
local notation "P" => adelicFramePairing σ a
local notation "F" => phaseFourier (frameHaar b) P
local notation "μ₀" => frameHaar b

/-- Scale only the archimedean coordinates of a triple. -/
def frameStretch (t : ℝ) : Z →+ Z where
  toFun x := (t • x.1,x.2)
  map_zero' := by simp
  map_add' x y := by simp [smul_add]

omit [Module.Finite ℚ B] in
@[simp] theorem frameStretch_apply (t : ℝ) (x : Z) : frameStretch t x = (t • x.1,x.2) := rfl

private theorem integral_stretch {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace J]
    (dx : Measure E) [dx.IsAddHaarMeasure] (ν : Measure J) [SFinite ν]
    {t : ℝ} (ht : 0 < t) (f : E × J → ℂ) :
    (∫ x, f (t • x.1,x.2) ∂dx.prod ν) = (↑(t ^ finrank ℝ E)⁻¹ : ℂ) * ∫ x, f x ∂dx.prod ν := by
  have hm : MeasurableEmbedding (Prod.map (fun x : E => t • x) (id : J → J)) := by
    let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero t ht.ne').toMeasurableEquiv
    exact (e.prodCongr (MeasurableEquiv.refl J)).measurableEmbedding
  change (∫ x, f (Prod.map (fun x : E => t • x) (id : J → J) x) ∂dx.prod ν) = _
  rw [← hm.integral_map, ← Measure.map_prod_map dx ν (measurable_const_smul t) measurable_id,
    Measure.map_id, Measure.map_addHaar_smul dx ht.ne', Measure.prod_smul_left,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity),
    Complex.real_smul]

omit [Module.Finite ℚ B] in
theorem adelicFramePairing_stretch {t : ℝ} (ht : t ≠ 0) (x y : Z) :
    P (frameStretch t x) (frameStretch t⁻¹ y) = P x y := by
  simp only [adelicFramePairing, frameStretch_apply]
  rw [frameTracePolar_smul, frameTracePolar_swap, frameTracePolar_smul, ← mul_assoc,
    inv_mul_cancel₀ ht, one_mul, frameTracePolar_swap]

variable [IsSimpleRing B]

theorem phaseWigner_dilation (hσ : σ.IsSecondKind) (f : Z → ℂ) {t : ℝ} (ht : 0 < t) (x y : Z) :
    phaseWigner μ₀ P (adelicFrameDilation σ t f) x y =
      phaseWigner μ₀ P f (frameStretch t x) (frameStretch t⁻¹ y) := by
  refine phaseWigner_change μ₀ P f (frameStretch t) (frameStretch t⁻¹)
    (t ^ (3 * finrank ℝ σ.realSkew)) ?_ (adelicFramePairing_stretch σ a ht.ne') x y
  intro g
  let dx : Measure X := addHaar
  let : dx.IsAddHaarMeasure := inferInstanceAs (addHaar (G := X)).IsAddHaarMeasure
  obtain ⟨ν,hν,hm⟩ := exists_addHaar_prod_right dx μ₀
  have hd : finrank ℝ X = (3 * finrank ℝ σ.realSkew) * 2 := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_real_eq_twice_skew σ hσ]
    omega
  simp only [frameStretch_apply, ← hm]
  rw [integral_stretch dx ν ht, hd, pow_mul t (3 * finrank ℝ σ.realSkew) 2, ← mul_assoc, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

variable {b σ a}

omit [IsSimpleRing B] in
private theorem stretch_box {f : Z → ℂ} (h : IsFrameBoxDominated f) (c t : ℝ) (ht : t ≠ 0)
    (hm : Measurable fun z : Z => c • f (frameStretch t z)) :
    IsFrameBoxDominated (fun z : Z => c • f (frameStretch t z)) := by
  have hd : HasTestDecay (fun _ : Unit => fun z : Z => f (frameStretch t z)) := by
    have hh := h.decay
    unfold HasTestDecay at hh ⊢
    refine hh.pullback (fun i : Unit × Z => ((),frameStretch t i.2)) _ _ _
      (fun K hK => ⟨K,hK,fun _ h => h⟩) (fun _ => le_rfl) (max 1 ‖t⁻¹‖) (le_max_left _ _) ?_
    rintro ⟨_,x⟩
    change ‖x.1‖ ≤ _ * ‖t • x.1‖
    exact le_trans (by rw [← norm_smul, inv_smul_smul₀ ht])
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨L,hL,φ,hφ⟩ := (hasTestDecay_iff_frameBox _).mp hd
  refine ⟨hm,L,hL,(c : ℂ) • φ,fun x => ?_⟩
  have he : frameBoxTest L ((c : ℂ) • φ : SchwartzMap X ℂ) x = c • frameBoxTest L φ x := by
    simp only [frameBoxTest, indicator, Function.comp_apply, _root_.smul_apply, Complex.real_smul]
    split <;> simp
  rw [he,norm_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (hφ () x) (norm_nonneg _)

theorem IsFrameWignerTest.dilation {f : Z → ℂ} (h : IsFrameWignerTest b σ a f)
    (hσ : σ.IsSecondKind) {t : ℝ} (ht : 0 < t) : IsFrameWignerTest b σ a (adelicFrameDilation σ t f) := by
  have hc : Continuous (adelicFrameDilation σ t f) :=
    (h.1.comp ((continuous_fst.const_smul t).prodMk continuous_snd)).const_smul (t ^ (3 * finrank ℝ σ.realSkew))
  refine ⟨hc,stretch_box h.2.1 _ _ ht.ne' hc.measurable,h.2.2.transport id _
    (fun _ x _ => frameStretch t x) (fun _ _ y => frameStretch t⁻¹ y) ?_
    (fun K hK => ⟨K,hK,fun _ _ _ h => h⟩) (max 1 (max ‖t⁻¹‖ ‖t‖)) (le_max_left _ _) ?_⟩
  · intro _ x y
    exact (congrArg norm (phaseWigner_dilation b σ a hσ f ht x y)).le
  intro _ x y
  let C := max 1 (max ‖t⁻¹‖ ‖t‖)
  change ‖(x.1,y.1)‖ ≤ C * ‖(t • x.1,t⁻¹ • y.1)‖
  change max ‖x.1‖ ‖y.1‖ ≤ C * max ‖t • x.1‖ ‖t⁻¹ • y.1‖
  apply max_le
  · calc
      _ = ‖t⁻¹‖ * ‖t • x.1‖ := by rw [← norm_smul,inv_smul_smul₀ ht.ne']
      _ ≤ _ := mul_le_mul (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _)
        (norm_nonneg _) (by positivity)
  · calc
      _ = ‖t‖ * ‖t⁻¹ • y.1‖ := by rw [← norm_smul,smul_inv_smul₀ ht.ne']
      _ ≤ _ := mul_le_mul (le_max_of_le_right (le_max_right _ _)) (le_max_right _ _)
        (norm_nonneg _) (by positivity)

end Langlands.Global.WeilSiegel
