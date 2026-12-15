import Langlands.Global.HermitianLeviReduction

/-! # Rational Levi actions on Wigner tests -/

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
open Langlands.Algebra

omit [Module.Finite ℚ B] in
private theorem tracePolar_levi (R : Type) [CommRing R] [Algebra ℚ R] (t : Bˣ)
    (x y : (R ⊗[ℚ] B) × (R ⊗[ℚ] B) × (R ⊗[ℚ] B)) :
    frameTracePolar (σ.baseChange R) (1 ⊗ₜ[ℚ] (a : B)) (extendedFrameRight R t x)
      (extendedFrameRight R (σ.units t⁻¹) y) =
    frameTracePolar (σ.baseChange R) (1 ⊗ₜ[ℚ] (a : B)) x y := by
  have he : (1 ⊗ₜ[ℚ] σ (↑t⁻¹ : B) : R ⊗[ℚ] B) * (1 ⊗ₜ[ℚ] σ (t : B)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,← σ.apply_mul,t.mul_inv,σ.apply_one]
    rfl
  have he' : (1 ⊗ₜ[ℚ] (t : B) : R ⊗[ℚ] B) * (1 ⊗ₜ[ℚ] (↑t⁻¹ : B)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,t.mul_inv]
    rfl
  simp only [frameTracePolar,extendedFrameRight_apply,σ.units_val,framePair_right_left,
    framePair_right_right,AlgebraInvolution.baseChange_tmul,σ.apply_apply,map_add]
  rw [regularTrace_mul_comm R _ _ (1 ⊗ₜ[ℚ] σ (↑t⁻¹ : B)), ← mul_assoc,he,one_mul,
    regularTrace_mul_comm R _ _ (1 ⊗ₜ[ℚ] (t : B)), ← mul_assoc,he',one_mul]

omit [Module.Finite ℚ B] in
theorem adelicFramePairing_levi (t : Bˣ) (x y : Z) :
    P (adelicFrameRight t x) (adelicFrameRight (σ.units t⁻¹) y) = P x y :=
  congrArg₂ splitCharacter (tracePolar_levi σ a ℝ t x.1 y.1) (tracePolar_levi σ a Af t x.2 y.2)

theorem integral_adelicFrameRight (t : Bˣ) (g : Z → ℂ) :
    (∫ x, g (adelicFrameRight t x) ∂μ₀) = ∫ x, g x ∂μ₀ := by
  have hm := measurePreserving_continuousFrameRight μ₀ (isAddFundamentalDomain_frameDomain b)
    (frameHaar_frameDomain b) t
  exact hm.integral_comp (continuousFrameRight t).toHomeomorph.measurableEmbedding g

theorem frameFourier_levi (t : Bˣ) (f : Z → ℂ) :
    F (f ∘ adelicFrameRight t) = (F f) ∘ adelicFrameRight (σ.units t⁻¹) := by
  ext y
  simp only [Function.comp_apply,phaseFourier]
  rw [← integral_adelicFrameRight b t (fun x => f x * (P x (adelicFrameRight (σ.units t⁻¹) y) : ℂ))]
  simp only [adelicFramePairing_levi]

theorem phaseWigner_levi (t : Bˣ) (f : Z → ℂ) (x y : Z) :
    phaseWigner μ₀ P (f ∘ adelicFrameRight t) x y =
      phaseWigner μ₀ P f (adelicFrameRight t x) (adelicFrameRight (σ.units t⁻¹) y) := by
  have h := phaseWigner_change μ₀ P f (adelicFrameRight t).toAddMonoidHom
    (adelicFrameRight (σ.units t⁻¹)) 1 (fun g => by simpa using integral_adelicFrameRight b t g)
    (adelicFramePairing_levi σ a t) x y
  simp only [one_smul] at h
  exact h

private theorem box_right {f : Z → ℂ} (h : IsFrameBoxDominated f) (t : Bˣ) :
    IsFrameBoxDominated (f ∘ adelicFrameRight t) := by
  let p : A := 1 ⊗ₜ[ℚ] (↑t⁻¹ : B)
  have hd : HasTestDecay (fun _ : Unit => f ∘ adelicFrameRight t) := by
    have hh := h.decay
    unfold HasTestDecay at hh ⊢
    refine hh.pullback (fun i : Unit × Z => ((),adelicFrameRight t i.2)) _ _ _
      ?_ (fun _ => le_rfl) (max 1 ‖(p,p,p)‖) (le_max_left _ _) ?_
    · intro K hK
      have hc : Continuous (extendedFrameRight Af t).symm := by
        change Continuous (fun x : Xf => frameRight (1 ⊗ₜ[ℚ] (↑t⁻¹ : B)) x)
        unfold frameRight
        fun_prop
      exact ⟨_,hK.image hc,fun i hi => ⟨_,hi,(extendedFrameRight Af t).symm_apply_apply i.2.2⟩⟩
    rintro ⟨_,x⟩
    let y := extendedFrameRight ℝ t x.1
    have he : y * (p,p,p) = x.1 := (extendedFrameRight ℝ t).symm_apply_apply _
    change ‖x.1‖ ≤ _ * ‖y‖
    have hb := norm_mul_le y (p,p,p)
    rw [he,mul_comm] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨L,hL,φ,hφ⟩ := (hasTestDecay_iff_frameBox _).mp hd
  exact ⟨h.1.comp (continuousFrameRight t).continuous.measurable,L,hL,φ,hφ ()⟩

variable [IsSimpleRing B] (ha : IsUnit (a : B))
include ha in
theorem IsFrameWignerTest.levi {f : Z → ℂ} (h : IsFrameWignerTest b σ a f) (t : Bˣ) :
    IsFrameWignerTest b σ a (f ∘ adelicFrameRight t) := by
  refine isFrameWignerTest_of_fourier b σ a ha _ (h.1.comp (continuousFrameRight t).continuous)
    (box_right h.2.1 t) ?_
  rw [frameFourier_levi]
  exact box_right h.transform_bound _

/-- The pullback by the inverse rational right action. -/
def frameWignerLevi (t : Bˣ) : Equiv.Perm (FrameWignerSpace b σ a) where
  toFun f := ⟨f.val ∘ adelicFrameRight t⁻¹, f.property.levi b σ a ha t⁻¹⟩
  invFun f := ⟨f.val ∘ adelicFrameRight t, f.property.levi b σ a ha t⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    exact congrArg f.val ((adelicFrameRight t).symm_apply_apply x)
  right_inv f := by
    apply Subtype.ext
    funext x
    exact congrArg f.val ((adelicFrameRight t).apply_symm_apply x)

theorem frameWignerCovariant_levi (t : Bˣ) :
    FrameWignerCovariant b σ a (frameWignerLevi b σ a ha t) (framePhaseLevi σ t) := by
  intro f p
  change ‖phaseWigner μ₀ P (f.val ∘ adelicFrameRight t⁻¹) (adelicFrameRight t p.1)
    (adelicFrameRight (σ.units t⁻¹) p.2)‖ = _
  rw [phaseWigner_levi, inv_inv,σ.units_inv]
  exact congrArg₂ (fun x y => ‖phaseWigner μ₀ P f.val x y‖)
    ((adelicFrameRight t).symm_apply_apply _) ((adelicFrameRight (σ.units t)).apply_symm_apply _)

end Langlands.Global.WeilSiegel
