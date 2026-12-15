import Langlands.Shimura.PEL.HarrisKottwitzVirtualRealHodge
import Langlands.Shimura.PEL.HarrisKottwitzVirtualDiagonalFunctional
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMModel
import Langlands.Shimura.PEL.HarrisTaylorCMPeriodSign

/-! # The real signs of the diagonal CM comparison -/
noncomputable section

open NumberField Langlands.CentralSimple
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
namespace VirtualForms
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ}
  (D : CentralSimpleUnitaryData E K A n) (γ : D.rationalInvolution.similitudes)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

open HarrisTaylorCMWeilLevel.InitialPolarization
open Langlands.AbelianScheme Langlands.Shimura.RegularHodge

/-- Extend a complex embedding to the real tensor algebra. -/
def realEmbedding {M : Type} [Ring M] [Algebra ℚ M] (τ : M →+* ℂ) :
    ℝ ⊗[ℚ] M →ₐ[ℝ] ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℝ ℂ) τ.toRatAlgHom (fun _ _ => Commute.all _ _)

@[simp] theorem realEmbedding_tmul {M : Type} [Ring M] [Algebra ℚ M]
    (τ : M →+* ℂ) (r : ℝ) (x : M) : realEmbedding τ (r ⊗ₜ[ℚ] x) = (r : ℂ) * τ x := rfl

local notation "P" => D.harrisHodgePELForm C
local notation "PR" => D.harrisHodgePELFormBaseChange C ℝ
local notation "V" => (ℝ ⊗[ℚ] A)

omit [IsScalarTower ℚ K A] in
private theorem compare {M : Type} [Field M] [NumberField M] [IsCMField M]
    (i : M →+* A) (hi : ∀ x, i (IsCMField.complexConj M x) = D.involution (i x))
    (a : Aˣ) (ψ : LinearMap.BilinForm ℚ M) (H : CMTraceBasis M) (m : M)
    (hrow : ∀ x, averageForm ψ H 1 (m * x) = P a.val (a.val * i x))
    (hn : ∃ x, P a.val (a.val * i x) ≠ 0)
    (hψ : ψ.IsAlt) (J : ℝ ⊗[ℚ] M) (hs : J ^ 2 = -1)
    (hp : ∀ x, x ≠ 0 → 0 < ψ.baseChange ℝ x (x * J)) (alg : Algebra ℚ M) :
    let value := fun τ : M →+* ℂ => @realEmbedding M _ DivisionRing.toRatAlgebra τ J
    letI := alg
    ∀ (j : ℝ ⊗[ℚ] M →ₐ[ℝ] V), Function.Injective j →
      (∀ r x, j (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] i x) →
      ∀ (J' : ℝ ⊗[ℚ] M), J' ^ 2 = -1 → (∀ x, x ≠ 0 → 0 < PR x (x * j J')) →
      IsCMField.complexConj M m = m ∧ ∀ τ : M →+* ℂ,
        ∃ r : ℝ, 0 < r ∧ τ m * realEmbedding τ J' = (r : ℂ) * value τ := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  intro value j hj hjt J' hs' hp'
  have heq (x y : M) : averageTwist ψ H m x y = P (a.val * i x) (a.val * i y) := by
    rw [averageForm_row, hrow, mul_comm (IsCMField.complexConj M x), map_mul i, hi,
      D.harrisHodgePELForm_right, mul_assoc]
  have ha : (averageTwist ψ H m).IsAlt := by
    intro x
    rw [heq, (D.harrisHodgePELForm_isAlt C).self_eq_zero]
  have hc := averageTwist_fixed ψ H m hψ ha (by simpa only [hrow] using hn)
  have hreal (x y : ℝ ⊗[ℚ] M) : (averageTwist ψ H m).baseChange ℝ x y =
      PR ((1 ⊗ₜ[ℚ] a.val) * j x) ((1 ⊗ₜ[ℚ] a.val) * j y) := by
    induction x using TensorProduct.inductionOn with
    | add x z ih iz => simp only [map_add, mul_add, LinearMap.add_apply, ih, iz]
    | tmul r x =>
      induction y using TensorProduct.inductionOn with
      | add y z ih iz => simp only [map_add, mul_add, ih, iz]
      | tmul s y =>
        rw [LinearMap.BilinForm.baseChange_tmul, heq, hjt, hjt,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, one_mul, D.harrisHodgePELFormBaseChange_tmul, Algebra.smul_def]
  have ht (x : ℝ ⊗[ℚ] M) (hx : x ≠ 0) : 0 < (averageTwist ψ H m).baseChange ℝ x (x * J') := by
    rw [hreal, map_mul j, ← mul_assoc]
    apply hp'
    have hu : IsUnit ((1 : ℝ) ⊗ₜ[ℚ] a.val) :=
      a.isUnit.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] V)
    exact fun h => hx (hj ((hu.mul_right_eq_zero.mp h).trans (map_zero j).symm))
  refine ⟨hc, fun τ => ?_⟩
  simpa only [value, realEmbedding_tmul, Complex.ofReal_one, one_mul] using
    averageTwist_sign ψ H m hc J J' hs hs' hp ht (realEmbedding τ)

local notation "S" => D.similitudeSubfield γ

/-- The diagonal row determines a real multiplier and compares the positive
Hodge structure with the normalized complex period structure. -/
theorem diagonal_sign (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    (hell : IsElliptic D γ) (F : RealHodgeFrame D γ C) (a : Aˣ)
    (ha : diagonalFunctional D γ C a.val ≠ 0) (b : VirtualChange (D := D) γ) :
    let eval := fun τ : (S) →+* ℂ => realEmbedding (M := ↥(S)) τ F.J
    letI := D.finite
    letI := D.similitudeSubfieldField γ hD
    letI := D.similitudeSubfieldBaseAlgebra γ
    letI : NumberField (S) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD γ hell
    ∀ {X : AbelianScheme ComplexBase} (u : ComplexExponentialSystem) (i : (S) →ₐ[ℚ] End0 X)
      (f : u.RegularPeriodFrame i) (Ω : ComplexRiemannForm (u.obj X).periodLattice)
      (H : CMTraceBasis (S)) (c : S),
      (∀ x : S, averageForm (u.normalizedRegularForm i f Ω) H 1 (c * (x * b.val.val)) =
        diagonalFunctional D γ C a.val x) →
      IsCMField.complexConj (S) c = c ∧ ∀ τ : (S) →+* ℂ,
        ∃ r : ℝ, 0 < r ∧ τ (c * b.val.val) * eval τ =
          (r : ℂ) * realEmbedding τ (conjugateHom (u.realRegularPeriodHom i f) Complex.I) := by
  let alg : Unit → Algebra ℚ (S) := fun _ => inferInstance
  have hn : ∃ x, diagonalFunctional D γ C a.val x ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD γ hell
  intro eval X u i f Ω H c hr
  let τ : (S) →+* ℂ := Classical.choice inferInstance
  have hs (x : S) : IsCMField.complexConj (S) x = D.similitudeSubfieldInvolution γ hD x := by
    apply τ.injective
    rw [IsCMField.complexEmbedding_complexConj, virtualReferenceConjugation D C hD γ hell]
  have hi (x : S) : (IsCMField.complexConj (S) x : A) = D.involution (x : A) := by
    rw [hs]; rfl
  let k := conjugateHom (u.realRegularPeriodHom i f)
  have hk : k Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hrow (x : S) : averageForm (u.normalizedRegularForm i f Ω) H 1 (c * b.val.val * x) =
      diagonalFunctional D γ C a.val x := by rw [mul_assoc, mul_comm b.val.val, hr]
  obtain ⟨hc, hsign⟩ := compare D C (S).val.toRingHom hi a (u.normalizedRegularForm i f Ω)
    H (c * b.val.val) hrow hn (u.normalizedRegularForm_isAlt i f Ω) (k Complex.I) hk
    (u.normalizedRegularForm_positive i f Ω) (alg ()) (inclusion D γ ℝ)
    (inclusion_real_injective D γ hD hreg) (inclusion_tmul D γ ℝ) F.J F.sq (F.positive D γ C)
  have hb : IsCMField.complexConj (S) b.val.val = b.val.val := Subtype.ext ((hi _).trans b.property)
  rw [map_mul, hb] at hc
  exact ⟨mul_right_cancel₀ b.val.ne_zero hc, hsign⟩

end VirtualForms
end Langlands.Shimura.PEL.KottwitzPointCount
