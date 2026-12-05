import Langlands.Shimura.PEL.HarrisRealHodgeCharacter
import Langlands.Shimura.PEL.HarrisRegularPeriod
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! # Real isometry of polarized regular Harris Hodge modules -/

noncomputable section

open NumberField _root_.Algebra
open scoped TensorProduct MatrixOrder ComplexOrder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL

private theorem exists_right_eigenmatrix {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsHermitian) (j : Fin n) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ, R ≠ 0 ∧ R * T = hT.eigenvalues j • R := by
  let U := hT.eigenvectorUnitary
  let E := Matrix.single j j (1 : ℂ)
  let R := E * (star U : Matrix (Fin n) (Fin n) ℂ)
  have he : T = (U : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ)) * (star U : Matrix (Fin n) (Fin n) ℂ) :=
    hT.spectral_theorem
  have hR : R * (U : Matrix (Fin n) (Fin n) ℂ) = E := by
    change E * (star U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = E
    rw [mul_assoc, Unitary.coe_star_mul_self, mul_one]
  have hdiag : E * Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ)) = hT.eigenvalues j • E := by
    ext i k
    simp only [Matrix.mul_diagonal, Matrix.smul_apply, E, Matrix.single]
    by_cases h : j = i ∧ j = k
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp [h]
  refine ⟨R, fun hz => ?_, ?_⟩
  · have hh := congrArg (fun m : Matrix (Fin n) (Fin n) ℂ => m j j) (hz ▸ hR)
    simp [E] at hh
  · calc
      R * T = R * ((U : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ)) *
            (star U : Matrix (Fin n) (Fin n) ℂ)) := congrArg (R * ·) he
      _ = E * Matrix.diagonal (fun i => (hT.eigenvalues i : ℂ)) *
          (star U : Matrix (Fin n) (Fin n) ℂ) := by
        rw [← mul_assoc, ← mul_assoc, hR]
      _ = _ := by rw [hdiag, smul_mul_assoc]

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "B" => (ℝ ⊗[ℚ] A)
local notation "σ" => D.rationalInvolution.baseChange ℝ
local notation "ψ" => D.harrisHodgePELFormBaseChange C ℝ
set_option quotPrecheck false in
local notation "h₀" => (D.realPositiveKottwitzHom C).val
set_option quotPrecheck false in
local notation "J₀" => (h₀).hom Complex.I
set_option quotPrecheck false in
local notation "J₋" => (h₀).hom (-Complex.I)

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
private theorem harrisComplexGenerator_inv : J₀ * J₋ = 1 := by
  rw [← map_mul, mul_neg, Complex.I_mul_I, neg_neg, map_one]

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
private theorem harrisComplexGenerator_inv' : J₋ * J₀ = 1 := by
  rw [← map_mul, neg_mul, Complex.I_mul_I, neg_neg, map_one]

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
private theorem exists_positiveTwistSquareRoot (t : Bˣ) (ht : σ (t : B) = (t : B))
    (hJ : Commute (t : B) J₀)
    (hP : ∀ x : B, x ≠ 0 → 0 < ψ (x * (t : B)) (x * J₀)) :
    ∃ b : Bˣ, b * (σ).units b = t ∧ Commute (b : B) J₀ := by
  classical
  let e := D.realMatrixEquiv C
  let T (τ : E →+* ℝ) := e (t : B) τ
  have hstar (x : B) : e ((h₀).twist x) = star (e x) := by
    rw [D.realPositiveKottwitzHom_val, AlgebraInvolution.ComplexHom.twist_conj]
    exact C.realComplexHom_twist_matrix D.totallyRealBasis x
  have htstar : (h₀).twist (t : B) = t := by
    rw [AlgebraInvolution.ComplexHom.twist_apply, ht]
    calc
      _ = J₋ * ((t : B) * J₀) := by rw [mul_assoc]
      _ = (J₋ * J₀) * (t : B) := by rw [hJ.eq, mul_assoc]
      _ = _ := by rw [harrisComplexGenerator_inv' D C, one_mul]
  have hs : ∀ τ, (T τ).IsHermitian := fun τ =>
    (congrFun ((hstar (t : B)).symm.trans (congrArg e htstar)) τ : _)
  have hpos (τ : E →+* ℝ) : (T τ).PosDef := by
    apply ((hs τ).posDef_iff_eigenvalues_pos).mpr
    intro j
    obtain ⟨R, hR, hRT⟩ := exists_right_eigenmatrix (hs τ) j
    let x := e.symm (Pi.single τ R)
    have he : e x = Pi.single τ R := e.apply_symm_apply _
    have hx : x ≠ 0 := by
      intro hz
      apply hR
      have h0 := congrFun (he.symm.trans ((congrArg e hz).trans (map_zero e))) τ
      simpa only [Pi.single_eq_same, Pi.zero_apply] using h0
    have hxt : x * (t : B) = ((hs τ).eigenvalues j) • x := by
      apply e.injective
      rw [map_mul, map_smul, he]
      funext a
      by_cases ha : a = τ
      · subst a
        simpa only [Pi.mul_apply, Pi.smul_apply, Pi.single_eq_same, T] using hRT
      · simp [Pi.single_eq_of_ne ha]
    have h := hP x hx
    rw [hxt, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have href : 0 < ψ x (x * J₀) := by
      have h0 := D.harrisHodgePELPolarizationForm_pos C x hx
      rw [CentralSimpleUnitaryData.harrisHodgePELPolarizationForm_apply,
        CentralSimpleUnitaryData.kottwitzPELHom_apply] at h0
      exact h0
    exact pos_of_mul_pos_left h href.le
  let S (τ : E →+* ℝ) := CFC.sqrt (T τ)
  have hS (τ : E →+* ℝ) : S τ * S τ = T τ :=
    CFC.sqrt_mul_sqrt_self _ (hpos τ).posSemidef.nonneg
  have hu : IsUnit S := Pi.isUnit_iff.mpr fun τ => isUnit_of_mul_isUnit_left (by
    rw [hS]
    exact (t.isUnit.map e.toMonoidHom).apply τ)
  let b := Units.map e.symm.toMonoidHom hu.unit
  have hb : e (b : B) = S := by
    change e (e.symm (hu.unit : (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)) = _
    rw [e.apply_symm_apply, IsUnit.unit_spec]
  have hbb : Commute (b : B) J₀ := by
    show (b : B) * J₀ = J₀ * (b : B)
    apply e.injective
    rw [map_mul, map_mul, hb]
    funext τ
    have hc : Commute (T τ) (e J₀ τ) := by
      show T τ * e J₀ τ = e J₀ τ * T τ
      have h0 := congrFun (congrArg e hJ.eq) τ
      simpa only [T, map_mul, Pi.mul_apply] using h0
    exact (hc.cfcₙ_nnreal NNReal.sqrt).eq
  have hbstar : (h₀).twist (b : B) = b := by
    apply e.injective
    rw [hstar, hb]
    funext τ
    exact (CFC.sqrt_nonneg (T τ)).star_eq
  have hbσ : σ (b : B) = b := calc
    _ = J₀ * (J₋ * σ (b : B) * J₀) * J₋ := by
      rw [show J₀ * (J₋ * σ (b : B) * J₀) * J₋ =
        (J₀ * J₋) * σ (b : B) * (J₀ * J₋) by simp only [mul_assoc],
        harrisComplexGenerator_inv D C, mul_one, one_mul]
    _ = J₀ * (b : B) * J₋ := congrArg (fun x : B => J₀ * x * J₋) hbstar
    _ = b := by rw [← hbb.eq, mul_assoc, harrisComplexGenerator_inv D C, mul_one]
  refine ⟨b, Units.ext ?_, hbb⟩
  change (b : B) * σ (b : B) = (t : B)
  rw [hbσ]
  apply e.injective
  rw [map_mul, hb]
  exact funext hS

omit [IsScalarTower ℚ F A] in
/-- The determinant and positivity conditions put the actual real Hodge
structure and polarization form in the reference isometry class. -/
theorem harrisRealHodgeComparison : HarrisRealHodgeComparisonStatement D C := by
  intro s hs H
  obtain ⟨u, hu⟩ := D.exists_harrisHodgeConjugatingUnit C H.hom H.determinant
  let sR := regularUnitDiagonal ℝ s
  let j := Units.map H.hom.toMonoidHom (Units.mk0 Complex.I Complex.I_ne_zero)
  let j₀ := Units.map (h₀).hom.toMonoidHom (Units.mk0 Complex.I Complex.I_ne_zero)
  have hsr : (σ).units sR = sR := by
    apply Units.ext
    change σ ((1 : ℝ) ⊗ₜ[ℚ] (s : A)) = (1 : ℝ) ⊗ₜ[ℚ] (s : A)
    simp [hs]
  have hj : j * sR * (σ).units j = sR := by
    apply Units.ext
    apply sub_eq_zero.mp
    apply (D.harrisHodgePELFormBaseChange_nondegenerate C ℝ).1
    intro y
    have hy := H.bilinear 1 y
    change ψ ((1 * (j : B)) * (sR : B)) (y * (j : B)) = ψ (1 * (sR : B)) y at hy
    have hr := D.harrisHodgePELFormBaseChange_right C ℝ (σ (j : B)) (1 * (j : B) * (sR : B)) y
    rw [AlgebraInvolution.apply_apply] at hr
    rw [← hr, one_mul, one_mul] at hy
    change ψ ((j : B) * (sR : B) * σ (j : B) - sR) y = 0
    rw [map_sub, LinearMap.sub_apply, hy, sub_self]
  have hJ0 : (σ).units j₀ = j₀⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    apply Units.ext
    change σ J₀ * J₀ = 1
    rw [(h₀).star_compatible, Complex.star_def, Complex.conj_I, harrisComplexGenerator_inv' D C]
  have hju : j₀ * u⁻¹ = u⁻¹ * j := by
    have he : j * u = u * j₀ := Units.ext hu
    calc
      _ = u⁻¹ * (u * j₀) * u⁻¹ := by group
      _ = _ := by rw [← he]; group
  have hσju : (σ).units u⁻¹ * (σ).units j₀ = (σ).units j * (σ).units u⁻¹ := by
    simpa only [(σ).units_mul] using congrArg (σ).units hju
  let t := u⁻¹ * sR * (σ).units u⁻¹
  have ht : σ (t : B) = (t : B) := by
    exact congrArg Units.val (show (σ).units t = t by
      simp only [t, (σ).units_mul, (σ).units_units, hsr, mul_assoc])
  have hcomm : Commute (t : B) J₀ := by
    have hh : j₀ * t * (σ).units j₀ = t := calc
      _ = (j₀ * u⁻¹) * sR * ((σ).units u⁻¹ * (σ).units j₀) := by simp only [t, mul_assoc]
      _ = u⁻¹ * (j * sR * (σ).units j) * (σ).units u⁻¹ := by rw [hju, hσju]; simp only [mul_assoc]
      _ = _ := by rw [hj]
    have hh' : j₀ * t * j₀⁻¹ = t := by rw [← hJ0]; exact hh
    have h2 : t * j₀ = j₀ * t := (mul_inv_eq_iff_eq_mul.mp hh').symm
    exact congrArg Units.val h2
  have hpos (x : B) (hx : x ≠ 0) : 0 < ψ (x * (t : B)) (x * J₀) := by
    have hxu : x * (↑u⁻¹ : B) ≠ 0 := by
      intro h
      apply hx
      have he := congrArg (fun x : B => x * (u : B)) h
      simpa only [mul_assoc, Units.inv_mul, mul_one, zero_mul] using he
    have h := H.positive (x * (↑u⁻¹ : B)) hxu
    have hs' : ((x * (↑u⁻¹ : B)) * (j : B)) = (x * J₀) * (↑u⁻¹ : B) := by
      have he := congrArg Units.val hju
      change J₀ * (↑u⁻¹ : B) = (↑u⁻¹ : B) * (j : B) at he
      rw [mul_assoc, ← he, ← mul_assoc]
    change 0 < ψ ((x * (↑u⁻¹ : B)) * (sR : B)) ((x * (↑u⁻¹ : B)) * (j : B)) at h
    rw [hs'] at h
    have hxt : x * (t : B) = (x * (↑u⁻¹ : B) * (sR : B)) * σ (↑u⁻¹ : B) := by
      simp only [t, Units.val_mul, AlgebraInvolution.units_val, mul_assoc]
    rw [hxt, D.harrisHodgePELFormBaseChange_right C ℝ, AlgebraInvolution.apply_apply]
    exact h
  obtain ⟨b, hb, hc⟩ := exists_positiveTwistSquareRoot D C t ht hcomm hpos
  refine ⟨u * b, ?_, ?_⟩
  · change (sR : B) = ↑(u * b) * σ ↑(u * b)
    apply congrArg Units.val (show sR = (u * b) * (σ).units (u * b) by
      rw [(σ).units_mul]
      calc
        _ = u * t * (σ).units u := by simp only [t, AlgebraInvolution.units_inv]; group
        _ = _ := by rw [← hb]; simp only [mul_assoc])
  · change H.hom Complex.I * ((u : B) * (b : B)) = ((u : B) * (b : B)) * J₀
    rw [← mul_assoc, hu, mul_assoc, ← hc.eq, mul_assoc]

end Langlands.Shimura.PEL
