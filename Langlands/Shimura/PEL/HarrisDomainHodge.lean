import Langlands.Shimura.PEL.HarrisHodgeInput
import Langlands.Shimura.Unitary.HarrisDistinguishedCompactFactor

/-! # The right complex structure on the Harris conjugacy domain -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option maxHeartbeats 900000

namespace Langlands.Shimura

universe u v w

section MatrixDomain

variable {n : ℕ} {I : Type v} [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisRealGroup n I d
local notation "h" => harrisDomainHom n I d
set_option quotPrecheck false in
local notation "ρ" => (harrisArchimedeanInvolution n I d).underlyingUnit
local notation "iUnit" => Units.mk0 Complex.I Complex.I_ne_zero

/-- Evaluation at `i` on the actual conjugacy quotient. The Kottwitz complex
structure on the right regular module uses its negative. -/
def harrisDomainMatrix (x : (h).Domain) : M :=
  (ρ (((h).realization x).hom iUnit) : M)

theorem harrisDomainMatrix_mk (g : G) :
    harrisDomainMatrix (QuotientGroup.mk g : (h).Domain) =
      (ρ g : M) * (ρ ((h).hom iUnit) : M) * (↑(ρ g)⁻¹ : M) := by
  change (ρ (((h).realization (QuotientGroup.mk g)).hom iUnit) : M) = _
  rw [ConjugationHom.realization, MulAction.ofQuotientStabilizer_mk,
    ConjugationHom.smul_hom_apply, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]

/-- The imaginary unit determines the actual conjugacy class. -/
theorem harrisDomainMatrix_injective :
    Function.Injective (harrisDomainMatrix : (h).Domain → M) := by
  intro x y he
  induction x using QuotientGroup.induction_on with
  | H g =>
    induction y using QuotientGroup.induction_on with
    | H k =>
      rw [harrisDomainMatrix_mk, harrisDomainMatrix_mk] at he
      apply QuotientGroup.eq.mpr
      apply mem_harrisKInfinity_of_commute d
      let J : M := ρ ((h).hom iUnit)
      have hcomm : J * (ρ (g⁻¹ * k) : M) = (ρ (g⁻¹ * k) : M) * J := by
        have h' := congrArg (fun U : M => (↑(ρ g)⁻¹ : M) * U * (ρ k : M)) he
        simpa only [J, map_mul, map_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left,
          Units.inv_mul, mul_one] using h'
      have hd := congrFun hcomm d
      change J d * (ρ (g⁻¹ * k) : M) d = (ρ (g⁻¹ * k) : M) d * J d at hd
      have hJ : J d = (-Complex.I) • signatureMatrix n (n - 1) :=
        harrisDomainHom_I_distinguished n I d
      rw [hJ, Matrix.smul_mul, Matrix.mul_smul] at hd
      exact (smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) hd).symm

theorem harrisDomainMatrix_smul (g : G) (x : (h).Domain) :
    harrisDomainMatrix (g • x) =
      (ρ g : M) * harrisDomainMatrix x * (↑(ρ g)⁻¹ : M) := by
  simp only [harrisDomainMatrix, ConjugationHom.realization_smul,
    ConjugationHom.smul_hom_apply, map_mul, map_inv, Units.val_mul]

theorem continuous_harrisDomainMatrix :
    Continuous (harrisDomainMatrix : (h).Domain → M) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  have hr : Continuous (fun g : G => (ρ g : M)) :=
    Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
  change Continuous (fun g : G => harrisDomainMatrix (QuotientGroup.mk g : (h).Domain))
  simp only [harrisDomainMatrix_mk, ← map_inv ρ]
  exact (hr.mul_const _).mul (hr.comp continuous_inv)

end MatrixDomain

namespace CentralSimpleUnitaryData

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "B" => (ℝ ⊗[ℚ] A)
local notation "ψ" => D.harrisHodgePELFormBaseChange C ℝ
set_option quotPrecheck false in
local notation "J₀" => (D.realPositiveKottwitzHom C).val.hom Complex.I
local notation "G" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "h" => harrisDomainHom n (E →+* ℝ) C.distinguished
local notation "σ" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
set_option quotPrecheck false in
local notation "ρ" => (C.realSimilitudesEquiv D.totallyRealBasis).symm

/-- The element defining right multiplication by `i` in the Kottwitz convention. -/
def domainKottwitzI (x : C.Domain) : B :=
  (D.realMatrixEquiv C).symm (-harrisDomainMatrix (show (h).Domain from x))

theorem domainKottwitzI_mk (g : G) :
    D.domainKottwitzI C (QuotientGroup.mk g : C.Domain) =
      ((ρ g).val.1 : B) * J₀ * (↑(ρ g).val.1⁻¹ : B) := by
  let e := D.realMatrixEquiv C
  let ν := (σ).underlyingUnit
  have hI : e J₀ = - (ν ((h).hom (Units.mk0 Complex.I Complex.I_ne_zero)) : _) := by
    change e ((D.realComplexHom C).hom (star Complex.I)) = _
    rw [Complex.star_def, Complex.conj_I, map_neg, map_neg]
    exact congrArg Neg.neg (e.apply_symm_apply ((harrisArchimedeanHom n _ C.distinguished).hom
      Complex.I))
  apply e.injective
  change e (e.symm (-harrisDomainMatrix (QuotientGroup.mk g : (h).Domain))) = _
  rw [e.apply_symm_apply, harrisDomainMatrix_mk, map_mul, map_mul, hI]
  have hval (a : (D.rationalInvolution.baseChange ℝ).similitudes) :
      (ν (C.realSimilitudesEquiv D.totallyRealBasis a) : _) = e (a.val.1 : B) := rfl
  have hg : e ((ρ g).val.1 : B) = (ν g : _) :=
    (hval (ρ g)).symm.trans (congrArg Units.val (congrArg ν
      ((C.realSimilitudesEquiv D.totallyRealBasis).apply_symm_apply g)))
  have hginv : e (↑(ρ g).val.1⁻¹ : B) = (↑(ν g)⁻¹ : _) := by
    change e (((ρ g)⁻¹).val.1 : B) = _
    rw [← hval, map_inv, MulEquiv.apply_symm_apply, map_inv]
  rw [hg, hginv, mul_neg, neg_mul]

/-- The imaginary unit determines the actual Harris domain point in the
original rational algebra after real scalar extension. -/
theorem domainKottwitzI_injective : Function.Injective (D.domainKottwitzI C) := by
  intro x y he
  exact harrisDomainMatrix_injective (neg_injective ((D.realMatrixEquiv C).symm.injective he))

/-- The complex structure is conjugated by the actual rational action. -/
theorem domainKottwitzI_smul (g : D.rationalInvolution.similitudes) (x : C.Domain) :
    D.domainKottwitzI C (g • x) =
      ((1 : ℝ) ⊗ₜ[ℚ] (g.val.1 : A)) * D.domainKottwitzI C x *
        ((1 : ℝ) ⊗ₜ[ℚ] (↑g.val.1⁻¹ : A)) := by
  let e := D.realMatrixEquiv C
  apply e.injective
  change e (e.symm (-harrisDomainMatrix (C.rationalMap g • (show (h).Domain from x)))) = _
  rw [e.apply_symm_apply, harrisDomainMatrix_smul, map_mul, map_mul,
    domainKottwitzI, e.apply_symm_apply, mul_neg, neg_mul]
  have htmul (a : A) : e ((1 : ℝ) ⊗ₜ[ℚ] a) = C.evaluation a :=
    C.realMatrixEquiv_one_tmul D.totallyRealBasis a
  rw [htmul, htmul] <;> rfl

/-- The polarization on the regular module is positive at the complex
structure of any positive-multiplier representative of the domain. -/
theorem harrisHodgeForm_pos_domain_mk (g : G)
    (hg : 0 < ((σ).multiplier g : ℝ)) (x : B) (hx : x ≠ 0) :
    0 < ψ x (x * D.domainKottwitzI C (QuotientGroup.mk g : C.Domain)) := by
  let u := (ρ g).val.1
  have he : x * D.domainKottwitzI C (QuotientGroup.mk g : C.Domain) * (u : B) =
      x * (u : B) * J₀ := by
    rw [D.domainKottwitzI_mk C]
    change x * ((u : B) * J₀ * (↑u⁻¹ : B)) * (u : B) = _
    simp only [mul_assoc, Units.inv_mul, mul_one]
  have hx' : x * (u : B) ≠ 0 := by
    intro h0
    have hunit := congrArg (fun y : B => y * (↑u⁻¹ : B)) h0
    exact hx (by simpa only [mul_assoc, Units.mul_inv, mul_one, zero_mul] using hunit)
  let S := D.harrisHodgePELBaseChangeSimilitudesEquiv C ℝ (MulOpposite.op (ρ g))
  have hform := PEL.bilinearSimilitudes.form_apply ψ S
    x (x * D.domainKottwitzI C (QuotientGroup.mk g : C.Domain))
  change ψ (x * (u : B)) (x * D.domainKottwitzI C (QuotientGroup.mk g : C.Domain) * (u : B)) =
    (PEL.bilinearSimilitudes.multiplier ψ S : ℝ) *
      ψ x (x * D.domainKottwitzI C (QuotientGroup.mk g : C.Domain)) at hform
  rw [he, show PEL.bilinearSimilitudes.multiplier ψ S = (σ).multiplier g by
    dsimp only [S]
    rw [D.harrisHodgePELBaseChangeSimilitudesEquiv_multiplier]
    exact ((C.realSimilitudesEquiv_multiplier D.totallyRealBasis (ρ g)).symm.trans
      (congrArg (σ).multiplier ((C.realSimilitudesEquiv D.totallyRealBasis).apply_symm_apply g)))] at hform
  apply pos_of_mul_pos_right _ hg.le
  rw [← hform]
  have h0 := D.harrisHodgePELPolarizationForm_pos C _ hx'
  rw [harrisHodgePELPolarizationForm_apply, kottwitzPELHom_apply] at h0
  exact h0

end CentralSimpleUnitaryData
end Langlands.Shimura
