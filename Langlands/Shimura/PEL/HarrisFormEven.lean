import Langlands.Shimura.PEL.HarrisFormArithmeticStatement
import Langlands.Shimura.PEL.HarrisFormNorms
import Langlands.Algebra.CentralSimple.LandherrDeterminantCriterion
import Langlands.Global.AdelicFunctoriality.Inclusion

/-! # The even-degree classification of locally standard Harris forms -/

noncomputable section

open NumberField _root_.Algebra Langlands.CentralSimple
open scoped TensorProduct

namespace Langlands.Shimura.PEL

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open Global Global.AdelicFunctoriality Landherr

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "σ" => D.rationalInvolution
local notation "τ" => harrisFixedFieldInvolution D
local notation "Af" => FiniteAdeles ℚ
local notation "Ef" => (E ⊗[ℚ] Af)
local notation "Ff" => (F ⊗[E] Ef)

/-- A real factorization projects to the original infinite completions
of the totally real field. -/
theorem harrisInfiniteFactorOfReal (s : Aˣ)
    (hs : ∃ x : (ℝ ⊗[ℚ] A)ˣ,
      (1 : ℝ) ⊗ₜ[ℚ] (s : A) = x * (σ).baseChange ℝ x)
    (v : NumberField.InfinitePlace E) :
    ∃ x : (v.Completion ⊗[E] A)ˣ,
      (1 : v.Completion) ⊗ₜ[E] (s : A) = x * (τ).baseChange v.Completion x := by
  letI : IsScalarTower ℚ E v.Completion := IsScalarTower.of_algebraMap_eq fun q =>
    ((algebraMap E v.Completion).map_rat_algebraMap q).symm
  let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal v)
  let f : ℝ →ₐ[ℚ] v.Completion := e.symm.toRatAlgEquiv.toAlgHom
  let π := harrisAlgebraEvaluation (E := E) (A := A) f
  obtain ⟨x, hx⟩ := hs
  refine ⟨Units.map π.toMonoidHom x, ?_⟩
  have h := congrArg π hx
  simp only [π, map_mul, harrisAlgebraEvaluation_tmul, map_one,
    harrisAlgebraEvaluation_involution] at h
  exact h

theorem LocallyStandardRegularForm.infinite_factor
    (s : LocallyStandardRegularForm σ) (v : NumberField.InfinitePlace E) :
    ∃ x : (v.Completion ⊗[E] A)ˣ,
      (1 : v.Completion) ⊗ₜ[E] (s.unit : A) = x * (τ).baseChange v.Completion x :=
  harrisInfiniteFactorOfReal D s.unit s.real_factor v

/-- The finite component map for rational coefficients at an actual
finite place of the fixed field. -/
def harrisFiniteCoefficientProjection (v : Global.FinitePlace E) :
    Af →ₐ[ℚ] FiniteCompletion E v :=
  ((RestrictedProduct.evalRingHom (FiniteCompletion E) v).comp
    (finiteAdeleInclusion (K := ℚ) (L := E))).toRatAlgHom

/-- The reduced norm of a finite-adelically standard twist has the
finite similitude multiplier to the power `n` times a quadratic norm. -/
theorem LocallyStandardRegularForm.finite_norm_factor
    (s : LocallyStandardRegularForm σ) :
    ∃ (c : Afˣ) (z : Ffˣ),
      harrisRelativeNorm D Af ((1 : Af) ⊗ₜ[ℚ] (s.unit : A)) =
        ((1 : F) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] (c : Af))) ^ n * (z : Ff) *
          tensorConj E F Ef (z : Ff) := by
  obtain ⟨c, g, hg⟩ := s.finite_factor
  let z := Units.map (harrisRelativeNorm D Af).toMonoidHom g
  refine ⟨c, z, ?_⟩
  have h := congrArg (harrisRelativeNorm D Af) hg
  simp only [map_mul, harrisRelativeNorm_scalar, harrisRelativeNorm_involution] at h
  exact h

private theorem harrisRelativeNorm_is_norm_of_even (hn : Even n)
    (s : LocallyStandardRegularForm σ) :
    ∃ z : Ff, harrisRelativeNorm D Af ((1 : Af) ⊗ₜ[ℚ] (s.unit : A)) =
      z * tensorConj E F Ef z := by
  obtain ⟨c, z, h⟩ := s.finite_norm_factor D
  obtain ⟨k, hk⟩ := hn
  let d : Ff := (1 : F) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] (c : Af))
  have hd : tensorConj E F Ef d = d := by simp [d]
  refine ⟨d ^ k * (z : Ff), ?_⟩
  change harrisRelativeNorm D Af ((1 : Af) ⊗ₜ[ℚ] (s.unit : A)) =
    d ^ n * (z : Ff) * tensorConj E F Ef (z : Ff) at h
  rw [h, hk, pow_add, map_mul, map_pow, hd]
  ring

/-- Real isometry and finite similitude imply global isometry in even degree. -/
theorem exists_harrisForm_isometry_of_even (hn : Even n)
    (s : LocallyStandardRegularForm σ) :
    ∃ x : Aˣ, (s.unit : A) = (x : A) * σ (x : A) := by
  letI := D.finite
  letI := D.central
  letI := D.simple
  apply numberFieldLandherr_of_finiteNorm E F A τ (harrisFixedFieldInvolution_center D)
    s.unit s.symmetric (s.infinite_factor D)
  obtain ⟨z, hz⟩ := harrisRelativeNorm_is_norm_of_even D hn s
  intro v
  let K := FiniteCompletion E v
  letI : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq fun q =>
    ((algebraMap E K).map_rat_algebraMap q).symm
  let f : Af →ₐ[ℚ] K := harrisFiniteCoefficientProjection v
  let π := harrisFixedFieldEvaluation (E := E) f
  let e := Algebra.TensorProduct.map (AlgHom.id E F) π
  refine ⟨e z, ?_⟩
  have h := congrArg e hz
  rw [map_mul, ← tensorConj_naturality, ← harrisRelativeNorm_evaluation] at h
  simp only [harrisAlgebraEvaluation_tmul, map_one] at h
  exact h

/-- The positive rational quotient of locally standard Harris forms
in even degree has just the class of the untwisted form. -/
theorem harrisFormClasses_subsingleton_of_even (hn : Even n) :
    Subsingleton (HarrisRegularFormClasses D) := by
  let base := LocallyStandardRegularForm.standard σ
  have hbase (c : HarrisRegularFormClasses D) : c = LocallyStandardRegularForm.classOf σ base := by
    induction c using Quotient.inductionOn with
    | _ s =>
      obtain ⟨x, hx⟩ := exists_harrisForm_isometry_of_even D hn s
      apply (LocallyStandardRegularForm.classOf_eq_iff σ s base).mpr
      refine ⟨x⁻¹, 1, zero_lt_one, ?_⟩
      have h := (σ).apply_mul (↑x⁻¹ : A) (x : A)
      rw [Units.inv_mul, (σ).apply_one] at h
      rw [hx, ← mul_assoc, Units.inv_mul, one_mul, ← h]
      simp [base, LocallyStandardRegularForm.standard]
  exact ⟨fun a b => (hbase a).trans (hbase b).symm⟩

end Langlands.Shimura.PEL
