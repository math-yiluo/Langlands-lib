import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentDiagonalCartan
import Langlands.Shimura.PEL.HarrisNonEllipticSingleClass
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # The diagonal subgroup in the multiplier-one Harris group -/

noncomputable section

open Algebra NumberField
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal
open SimilitudeAmbient

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  [Module.Finite ℚ A]

local notation "I" => (E →+* ℝ)
local notation "B" => SimilitudeAmbient A
local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "S°" => (R°).zeroReductive (isInnerType_harrisIdentityComponent D C)
local notation "Z" => (R°).zeroGroup
local notation "𝔤" => (S°).lieAlgebra
local notation "𝔱" => harrisIdentityComponentTorus D C
local notation "T" => (S°).compactCartanSubgroup 𝔱
local notation "mat" => harrisAmbientMatrices D C
local notation:max "P" g:max => pointMatrices D C (g : Z).1.1
local notation "J" τ:max => signatureMatrix n (if τ = C.distinguished then n - 1 else n)

/-- The multiplier-one group maps into the units of the matrix algebra at each real place. -/
def harrisIdentityComponentMatrixUnit (τ : I) : Z →* (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  (Units.map ((Pi.evalAlgHom ℝ (fun _ : I => Matrix (Fin n) (Fin n) ℂ) τ).comp mat).toMonoidHom).comp
    (S°).toUnits

omit [Module.Finite ℚ A] in
@[simp] theorem harrisIdentityComponentMatrixUnit_val (τ : I) (g : Z) :
    ↑(harrisIdentityComponentMatrixUnit D C τ g) = P g τ := rfl

omit [Module.Finite ℚ A] in
/-- The unit-valued chart intertwines multiplication and inversion. -/
theorem harrisIdentityComponent_pointMatrices_mul_inv (τ : I) (g : Z) :
    P g τ * P (g⁻¹) τ = 1 := by
  change (harrisIdentityComponentMatrixUnit D C τ g : Matrix (Fin n) (Fin n) ℂ) *
    (harrisIdentityComponentMatrixUnit D C τ g⁻¹ : Matrix (Fin n) (Fin n) ℂ) = _
  rw [map_inv, Units.mul_inv]

/-- The matrix of a group exponential is the exponential of its Lie algebra matrix. -/
theorem harrisIdentityComponent_exp_matrices (X : 𝔤) (τ : I) :
    P ((S°).exp X) τ = NormedSpace.exp (mat (X : B) τ) := by
  let := moduleNormedRing B
  let := moduleNormedAlgebra B
  have := moduleNormedRing_completeSpace B
  let p := (Pi.evalAlgHom ℝ (fun _ : I => Matrix (Fin n) (Fin n) ℂ) τ).comp mat
  have hp : Continuous p := p.toLinearMap.continuous_of_finiteDimensional
  change p ((S°).toUnits ((S°).exp X) : B) = NormedSpace.exp (p X)
  rw [(S°).coe_toUnits_exp]
  apply NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) p hp
  rw [NormedSpace.expSeries_radius_eq_top]
  exact edist_lt_top _ _

/-- The torus exponential has the entrywise circle exponential on its diagonal. -/
theorem harrisIdentityComponent_exp_angles (t : I → Fin n → ℝ) (τ : I) :
    P ((S°).exp (harrisIdentityComponentAngles D C t).1) τ =
      Matrix.diagonal (fun a => Complex.exp (Complex.I * (t τ a : ℂ))) := by
  rw [harrisIdentityComponent_exp_matrices D C, harrisIdentityComponentAngles_matrices,
    Matrix.exp_diagonal]
  congr 1
  funext a
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

/-- Exponentials of diagonal Lie algebra elements lie in the compact Cartan subgroup. -/
theorem harrisIdentityComponent_exp_mem_torus (X : 𝔱) : (S°).exp X.1 ∈ T := by
  rw [RealReductiveGroup.mem_compactCartanSubgroup]
  refine ⟨(S°).exp_mem_connectedComponentOfOne _, fun Y hY => ?_⟩
  obtain ⟨t, rfl⟩ := (harrisIdentityComponentAngles D C).surjective X
  let g := (S°).exp (harrisIdentityComponentAngles D C t).1
  apply harrisIdentityComponent_lieMatrices_injective D C
  change mat (((S°).adjoint g Y : 𝔤) : B) = mat (Y : B)
  rw [harrisIdentityComponent_adjoint_matrices D C]
  funext τ
  change P g τ * mat (Y : B) τ * P (g⁻¹) τ = mat (Y : B) τ
  have hcomm : P g τ * mat (Y : B) τ = mat (Y : B) τ * P g τ := by
    have hy : (mat (Y : B) τ).IsDiag := hY τ
    dsimp only [g]
    rw [harrisIdentityComponent_exp_angles D C, ← hy.diagonal_diag,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    exact mul_comm _ _
  rw [hcomm, mul_assoc, harrisIdentityComponent_pointMatrices_mul_inv D C, mul_one]

/-- A diagonal multiplier-one block has entries of norm one. -/
theorem harrisIdentityComponent_diag_norm (g : Z) (τ : I) (d : Fin n → ℂ)
    (hd : P g τ = Matrix.diagonal d) (a : Fin n) : ‖d a‖ = 1 := by
  have hm := multiplier_eq_one_of_mem_identityComponent_zeroGroup D.rationalInvolution
    (D.realPositiveKottwitzHom C) g.2
  have h := conjTranspose_pointMatrices_similitude D C g.1.1 τ
  rw [hd, hm, Units.val_one, Complex.ofReal_one, one_smul, Matrix.diagonal_conjTranspose,
    signatureMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal] at h
  have he := congrArg (fun Q : Matrix (Fin n) (Fin n) ℂ => Q a a) h
  simp only [Matrix.diagonal_apply_eq, Pi.star_apply] at he
  let s : ℂ := if a.val < (if τ = C.distinguished then n - 1 else n) then 1 else -1
  change star (d a) * s * d a = s at he
  have hs : s ≠ 0 := by dsimp [s]; split_ifs <;> norm_num
  have hh : star (d a) * d a = 1 := by
    apply mul_right_cancel₀ hs
    calc (star (d a) * d a) * s = star (d a) * s * d a := by ring
      _ = 1 * s := he.trans (one_mul s).symm
  have hsq : Complex.normSq (d a) = 1 := by
    apply Complex.ofReal_injective
    simpa [Complex.normSq_eq_conj_mul_self, Complex.star_def] using hh
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (d a)]

/-- Every diagonal multiplier-one point is the exponential of a diagonal Lie algebra element. -/
theorem harrisIdentityComponent_exists_exp_angles (g : Z) (hg : ∀ τ, (P g τ).IsDiag) :
    ∃ t : I → Fin n → ℝ, (S°).exp (harrisIdentityComponentAngles D C t).1 = g := by
  have hnorm τ a : ‖P g τ a a‖ = 1 :=
    harrisIdentityComponent_diag_norm D C g τ _ (hg τ).diagonal_diag.symm a
  have harg (τ : I) (a : Fin n) : ∃ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) = P g τ a a := by
    have hmem : P g τ a a ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, hnorm]
    rw [← Complex.range_exp_mul_I] at hmem
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, (congrArg Complex.exp (mul_comm _ _)).trans ht⟩
  choose t ht using harg
  refine ⟨t, harrisIdentityComponent_pointMatrices_injective D C ?_⟩
  funext τ
  change P ((S°).exp (harrisIdentityComponentAngles D C t).1) τ = P g τ
  rw [harrisIdentityComponent_exp_angles D C]
  exact (congrArg Matrix.diagonal (funext (ht τ))).trans (hg τ).diagonal_diag

/-- The compact Cartan subgroup consists of the blockwise diagonal points. -/
theorem mem_harrisIdentityComponent_compactCartanSubgroup_iff (g : Z) :
    g ∈ T ↔ ∀ τ, (P g τ).IsDiag := by
  constructor
  · intro hg τ a b hab
    let X := harrisIdentityComponentAngles D C (fun _ c => (c.val : ℝ))
    have he := (S°).mem_compactCartanSubgroup.mp hg |>.2 X.1 X.2
    have h := congrArg (fun Y : 𝔤 => mat (Y : B) τ) he
    rw [harrisIdentityComponent_adjoint_matrices D C] at h
    change P g τ * mat (X.1 : B) τ * P (g⁻¹) τ = mat (X.1 : B) τ at h
    have hi : P (g⁻¹) τ * P g τ = 1 := by
      simpa only [inv_inv] using harrisIdentityComponent_pointMatrices_mul_inv D C τ g⁻¹
    have hcomm : P g τ * mat (X.1 : B) τ = mat (X.1 : B) τ * P g τ := by
      have hh := congrArg (fun Q => Q * P g τ) h
      rwa [mul_assoc (P g τ * mat (X.1 : B) τ), hi, mul_one] at hh
    dsimp only [X] at hcomm
    rw [harrisIdentityComponentAngles_matrices D C] at hcomm
    have hh := congrArg (fun Q : Matrix (Fin n) (Fin n) ℂ => Q a b) hcomm
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hh
    have hz : P g τ a b * (Complex.I * (b.val : ℂ) - Complex.I * (a.val : ℂ)) = 0 := by
      rw [mul_sub, mul_comm (P g τ a b) (Complex.I * (a.val : ℂ)), sub_eq_zero]
      exact hh
    refine (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr ?_)
    intro h'
    apply hab
    apply Fin.ext
    have hi' := congrArg Complex.im h'
    simp at hi'
    exact_mod_cast hi'.symm
  · intro hg
    obtain ⟨t, rfl⟩ := harrisIdentityComponent_exists_exp_angles D C g hg
    exact harrisIdentityComponent_exp_mem_torus D C (harrisIdentityComponentAngles D C t)

end Langlands.RealReductive.Bridge
