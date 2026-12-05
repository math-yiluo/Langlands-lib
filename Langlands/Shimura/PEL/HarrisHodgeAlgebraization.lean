import Langlands.AbelianScheme.ComplexRiemannLattice
import Langlands.AbelianScheme.ComplexRationalLift
import Langlands.Shimura.PEL.HarrisRegularPeriod
import Langlands.Shimura.PEL.RegularHodgeConjugate
import Langlands.Shimura.PEL.RegularFormScalarChange

/-! # Algebraizing a polarized regular Harris Hodge structure -/

noncomputable section

open CategoryTheory NumberField _root_.Algebra
open scoped TensorProduct

namespace Langlands.Shimura.PEL

open Langlands.AbelianScheme
open Langlands.Shimura.RegularHodge

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "B" => (ℝ ⊗[ℚ] A)

/-- An algebraization in the Harris–Taylor normalization, with the
conjugate complex structure and the corresponding sign of the form. -/
structure HarrisHodgeAlgebraization (u : ComplexExponentialSystem)
    (s : LocallyStandardRegularForm σ) (H : HarrisRegularHodge D C s.unit) where
  X : AbelianScheme ComplexBase
  lieEquiv : B ≃ₗ[ℝ] (Fin (u.obj X).dimension → ℂ)
  complex_structure (x : B) : lieEquiv (x * conjugateHom H.hom Complex.I) =
    Complex.I • lieEquiv x
  periods_eq : LinearMap.range (u.rationalPeriodInclusion X) =
    LinearMap.range ((lieEquiv.toLinearMap.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℝ A 1))
  action : A →ₐ[ℚ] End0 X
  action_eq (a : A) (x : B) :
    u.rationalCoordinateDifferential (action a).asHom (lieEquiv x) =
      lieEquiv (((1 : ℝ) ⊗ₜ[ℚ] a) * x)
  form : ComplexRiemannForm (u.obj X).periodLattice
  form_eq (x y : B) : form.realForm (lieEquiv x) (lieEquiv y) = -harrisRealTwist D C s.unit x y

/-- Riemann algebraization and full faithfulness give the actual abelian
scheme and rational action for the prescribed regular Hodge structure. -/
theorem exists_harrisHodgeAlgebraization (u : ComplexExponentialSystem) (hR : ComplexRiemannStatement)
    (s : LocallyStandardRegularForm σ) (H : HarrisRegularHodge D C s.unit) :
    Nonempty (HarrisHodgeAlgebraization D C u s H) := by
  let k := conjugateHom H.hom
  let β := Module.finBasis ℂ (submodule k)
  let r := (realHodgeEquiv k).trans (β.equivFun.restrictScalars ℝ)
  have hrI (x : B) : r (x * k Complex.I) = Complex.I • r x := by
    change β.equivFun (realHodgeEquiv k (x * k Complex.I)) = _
    rw [realHodgeEquiv_I, map_smul]
    rfl
  let ψ := -regularFormTwist (D.harrisHodgePELForm C) s.unit
  have hψ : ψ.baseChange ℝ = -harrisRealTwist D C s.unit := by
    rw [show ψ = -regularFormTwist (D.harrisHodgePELForm C) s.unit from rfl,
      baseChange_neg_form,
      regularFormTwist_baseChange (D.harrisHodgePELForm C) s.unit ℝ]
    rfl
  have halt : (ψ.baseChange ℝ).IsAlt := by
    rw [hψ, LinearMap.BilinForm.isAlt_neg]
    apply regularFormTwist_isAlt ((σ).baseChange ℝ)
      (D.harrisHodgePELFormBaseChange C ℝ) (D.harrisHodgePELFormBaseChange_right C ℝ)
      (D.harrisHodgePELFormBaseChange_isAlt C ℝ)
    change ((σ).baseChange ℝ) ((1 : ℝ) ⊗ₜ[ℚ] (s.unit : A)) = _
    rw [AlgebraInvolution.baseChange_tmul, s.symmetric]
    rfl
  have hrI' (x) : r.symm (Complex.I • x) = r.symm x * k Complex.I := by
    apply r.injective
    rw [LinearEquiv.apply_symm_apply, hrI, LinearEquiv.apply_symm_apply]
  let T := complexRiemannLattice r ψ halt
    (fun x y => by
      rw [hψ, hrI', hrI']
      simpa only [k, conjugateHom_I, mul_neg, LinearMap.neg_apply, map_neg, neg_neg] using
        congrArg Neg.neg (H.bilinear (r.symm x) (r.symm y)))
    (fun x hx => by
      rw [hψ, hrI']
      change 0 < (-harrisRealTwist D C s.unit) (r.symm x) (r.symm x * conjugateHom H.hom Complex.I)
      simpa only [conjugateHom_I, mul_neg, LinearMap.neg_apply, map_neg, neg_neg] using
        H.positive (r.symm x) (fun he => hx (r.symm.map_eq_zero_iff.mp he)))
  letI := T.discrete
  letI := T.full
  obtain ⟨X, e, he⟩ := hR.1 u _ T.lattice T.form
  let r' := r.trans (e.restrictScalars ℝ)
  have hr'I (x : B) : r' (x * k Complex.I) = Complex.I • r' x := by
    change e (r (x * k Complex.I)) = _
    rw [hrI, map_smul]
    rfl
  have hspan : LinearMap.range (u.rationalPeriodInclusion X) =
      LinearMap.range ((r'.toLinearMap.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℝ A 1)) := by
    rw [u.range_rationalPeriodInclusion, ← he]
    change Submodule.span ℚ ((e.toLinearMap.restrictScalars ℚ) '' (T.lattice : Set _)) = _
    rw [← Submodule.map_span, T.rational_span, ← LinearMap.range_comp]
    rfl
  let iR : A →ₐ[ℚ] B := Algebra.TensorProduct.includeRight
  let iC : B →ₐ[ℝ] (ℂ ⊗[ℝ] B) := Algebra.TensorProduct.includeRight
  let ρ := ((β.equivFun.trans e).conjRingEquiv).toRingHom.comp
    ((leftAction k).toRingHom.comp (iC.toRingHom.comp iR.toRingHom))
  have hρ (a : A) (x : B) : ρ a (r' x) = r' (((1 : ℝ) ⊗ₜ[ℚ] a) * x) := by
    change (β.equivFun.trans e).conj (leftAction k
      ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] a))) ((β.equivFun.trans e) (realHodgeEquiv k x)) = _
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact congrArg (β.equivFun.trans e) (realHodgeEquiv_left k _ x).symm
  have hρL (a : A) (x) (hx : x ∈ (u.obj X).periodLattice) :
      ρ a x ∈ LinearMap.range (u.rationalPeriodInclusion X) := by
    have hx' : x ∈ LinearMap.range (u.rationalPeriodInclusion X) :=
      ⟨(1 : ℚ) ⊗ₜ[ℤ] ⟨x, hx⟩, by simp⟩
    rw [hspan] at hx' ⊢
    obtain ⟨b, rfl⟩ := hx'
    refine ⟨a * b, ?_⟩
    change r' ((1 : ℝ) ⊗ₜ[ℚ] (a * b)) = ρ a (r' ((1 : ℝ) ⊗ₜ[ℚ] b))
    rw [hρ, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  let i := u.liftRationalAction hR.2 ρ hρL
  let Br := T.form.realForm.compl₁₂
    (e.symm.toLinearMap.restrictScalars ℝ) (e.symm.toLinearMap.restrictScalars ℝ)
  have hB (x y : (u.obj X).periodLattice) : ∃ z : ℤ, Br x y = (z : ℝ) := by
    have mem (z : (u.obj X).periodLattice) : e.symm z.val ∈ T.lattice := by
      obtain ⟨zv, hzv⟩ : ∃ zv, zv = z.val := ⟨_, rfl⟩
      have hz : zv ∈ (u.obj X).periodLattice := hzv ▸ z.property
      rw [← he] at hz
      obtain ⟨w, hw, hwz⟩ := hz
      change e w = zv at hwz
      rw [← hzv, ← hwz, e.symm_apply_apply]
      exact hw
    let v : T.lattice := ⟨e.symm x.val, mem x⟩
    let w : T.lattice := ⟨e.symm y.val, mem y⟩
    exact ⟨T.form.integralForm v w, T.form.integral_agreement v w⟩
  let Ω := ComplexRiemannForm.ofIntegralValues _ Br hB
    (fun x => T.form.alternating.self_eq_zero (e.symm x))
    (fun x y => by simpa [Br, LinearMap.compl₁₂_apply] using
      T.form.complex_invariant (e.symm x) (e.symm y))
    (fun x hx => by simpa [Br, LinearMap.compl₁₂_apply] using
      T.form.positive (e.symm x) (fun h => hx (e.symm.map_eq_zero_iff.mp h)))
  refine ⟨⟨X, r', hr'I, hspan, i, ?_, Ω, ?_⟩⟩
  · intro a x
    rw [show i = u.liftRationalAction hR.2 ρ hρL from rfl,
      ComplexExponentialSystem.rationalCoordinateDifferential_liftRationalAction, hρ]
  · intro x y
    change T.form.realForm (e.symm (e (r x))) (e.symm (e (r y))) =
      (-harrisRealTwist D C s.unit) x y
    rw [e.symm_apply_apply, e.symm_apply_apply, T.real_eq, hψ]

end Langlands.Shimura.PEL
