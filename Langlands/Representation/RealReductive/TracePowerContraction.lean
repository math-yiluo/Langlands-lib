import Langlands.Representation.RealReductive.CasimirElement
import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-! # Contraction of elements with vanishing regular power traces -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open _root_.Polynomial
open scoped _root_.Algebra

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]

omit [FiniteDimensional ℝ A] in
private theorem regularTrace_mul_adjoin_eq_zero {x : A}
    (hx : ∀ n : ℕ, regularTrace A (x ^ (n + 1)) = 0) (y : ℝ[x]) :
    regularTrace A (x * (y : A)) = 0 := by
  obtain ⟨p, hp⟩ := Algebra.adjoin_eq_exists_aeval ℝ x y
  rw [← hp]
  clear hp
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, add_zero]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, map_mul (aeval x), aeval_C, map_pow, aeval_X,
      ← Algebra.smul_def, mul_smul_comm, ← pow_succ', map_smul, hx, smul_zero]

private theorem exists_idempotent_multiple (B : Type*) [CommRing B] [IsArtinianRing B]
    (x : B) : ∃ (y : B) (n : ℕ), IsIdempotentElem (x * y) ∧ x ^ n * (x * y) = x ^ n := by
  obtain ⟨n, z, hz⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : B)
  rw [smul_eq_mul, smul_eq_mul, mul_one, pow_succ, mul_assoc] at hz
  have h (m : ℕ) : x ^ n * (x * z) ^ m = x ^ n := by
    induction m with
    | zero => rw [pow_zero, mul_one]
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, hz]
  refine ⟨z * (x * z) ^ n, n, ?_⟩
  rw [← mul_assoc, ← pow_succ']
  refine ⟨?_, h _⟩
  change (x * z) ^ (n + 1) * (x * z) ^ (n + 1) = (x * z) ^ (n + 1)
  calc
    _ = x ^ n * (x * z) ^ (n + 1) * (x * z ^ (n + 1)) := by ring
    _ = _ := by rw [h]; ring

/-- The positive regular power traces detect nilpotence in any finite-dimensional
real associative algebra. -/
theorem isNilpotent_of_regularTrace_pow_eq_zero {x : A}
    (hx : ∀ n : ℕ, regularTrace A (x ^ (n + 1)) = 0) : IsNilpotent x := by
  let B := ℝ[x]
  let : IsArtinianRing B := isArtinian_of_tower ℝ inferInstance
  let a : B := ⟨x, Algebra.self_mem_adjoin_singleton ℝ x⟩
  obtain ⟨y, n, he, hn⟩ := exists_idempotent_multiple B a
  let e := x * (y : A)
  have he' : e * e = e := congrArg (fun z : B => (z : A)) he.eq
  have hid : IsIdempotentElem (LinearMap.mulLeft ℝ e) := by
    change LinearMap.mulLeft ℝ e * LinearMap.mulLeft ℝ e = _
    ext z
    change e * (e * z) = e * z
    rw [← mul_assoc, he']
  have he0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid (regularTrace_mul_adjoin_eq_zero hx y)
  have he0' : e = 0 := by simpa using LinearMap.congr_fun he0 1
  have hn' := congrArg (fun z : B => (z : A)) hn
  change (↑(a ^ n) : A) * e = ↑(a ^ n) at hn'
  rw [he0', mul_zero, Subalgebra.coe_pow] at hn'
  exact ⟨n, hn'.symm⟩

namespace RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- Squared length along the adjoint orbit, measured in the positive trace form. -/
def adjointTraceEnergy (X : R.lieAlgebra) (g : G) : ℝ :=
  R.lieTraceForm (R.adjoint g X) (R.adjoint g X)

@[simp] theorem adjointTraceEnergy_one (X : R.lieAlgebra) :
    R.adjointTraceEnergy X 1 = R.lieTraceForm X X := by
  have h : R.adjoint 1 X = X := by
    apply Subtype.ext
    simp
  rw [adjointTraceEnergy, h]

private theorem bracket_trace_identity (X Z : R.lieAlgebra) :
    R.lieTraceForm ⁅X, Z⁆ X = R.lieTraceForm Z ⁅R.daggerLie X, X⁆ := by
  change involutionTraceForm R.dagger ((X : A) * Z - Z * X) X =
    involutionTraceForm R.dagger Z (R.dagger X * X - X * R.dagger X)
  simp only [map_sub, LinearMap.sub_apply]
  rw [involutionTraceForm_mul_left R.dagger (X : A) (Z : A) (X : A),
    involutionTraceForm_mul_right R.dagger (X : A) (Z : A) (X : A)]

private theorem bracket_eq_zero_of_minimal_trace (X : R.lieAlgebra)
    (hmin : ∀ g : G, R.lieTraceForm X X ≤ R.lieTraceForm (R.adjoint g X) (R.adjoint g X)) :
    ⁅R.daggerLie X, X⁆ = 0 := by
  let Z := ⁅R.daggerLie X, X⁆
  let u (t : ℝ) := R.adjoint (R.exp (t • Z)) X
  have hu : u 0 = X := by
    simp only [u, zero_smul, R.exp_zero]
    apply Subtype.ext
    simp
  have hd : HasDerivAt u ⁅Z, X⁆ 0 := by
    have h : HasDerivAt u ⁅Z, u 0⁆ 0 := R.hasDerivAt_adjoint_exp_smul_apply Z X 0
    rwa [hu] at h
  let j := R.lieAlgebra.toSubmodule.subtype
  let B : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra →ₗ[ℝ] ℝ :=
    (involutionTraceForm R.dagger).compl₁₂ j j
  let b : R.lieAlgebra →L[ℝ] R.lieAlgebra →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)
  have hm : IsLocalMin (fun t => b (u t) (u t)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    rw [hu]
    exact hmin _
  have he := hm.hasDerivAt_eq_zero (b.hasDerivAt_of_bilinear (fun _ => hd) (fun _ => hd))
  rw [hu] at he
  change R.lieTraceForm X ⁅Z, X⁆ + R.lieTraceForm ⁅Z, X⁆ X = 0 at he
  rw [R.lieTraceForm_comm, ← lie_skew, lieTraceForm, NegMemClass.coe_neg, map_neg,
    LinearMap.neg_apply] at he
  have ha := R.bracket_trace_identity X Z
  change R.lieTraceForm ⁅X, Z⁆ X = R.lieTraceForm Z Z at ha
  by_contra hn
  have hp : 0 < R.lieTraceForm Z Z := involutionTraceForm_self_pos R.dagger_isPositive
    (show (Z : A) ≠ 0 from fun e => hn (Subtype.ext e))
  change -R.lieTraceForm ⁅X, Z⁆ X + -R.lieTraceForm ⁅X, Z⁆ X = 0 at he
  linarith

/-- A nonzero Lie element with vanishing positive regular power traces admits
an adjoint translate strictly shorter in the positive trace form. -/
theorem exists_adjoint_trace_lt_of_regularTrace_pow_eq_zero (X : R.lieAlgebra)
    (hne : X ≠ 0) (hx : ∀ n : ℕ, regularTrace A ((X : A) ^ (n + 1)) = 0) :
    ∃ g : G, R.adjointTraceEnergy X g < R.adjointTraceEnergy X 1 := by
  rw [adjointTraceEnergy_one]
  by_contra! hmin
  have hb := congrArg (fun z : R.lieAlgebra => (z : A)) (R.bracket_eq_zero_of_minimal_trace X hmin)
  have hc : Commute (R.dagger (X : A)) (X : A) := sub_eq_zero.mp hb
  have hf := hc.isNilpotent_mul_left (isNilpotent_of_regularTrace_pow_eq_zero hx)
  have ht := LinearMap.isNilpotent_trace_of_isNilpotent
    ((LinearMap.isNilpotent_mulLeft_iff ℝ _).mpr hf)
  have hz : regularTrace A (R.dagger (X : A) * (X : A)) = 0 := isNilpotent_iff_eq_zero.mp ht
  have hp := involutionTraceForm_self_pos R.dagger_isPositive
    (show (X : A) ≠ 0 from fun e => hne (Subtype.ext e))
  rw [involutionTraceForm_apply, hz, add_zero] at hp
  exact lt_irrefl _ hp

end RealReductiveGroup
end Langlands.RealReductive
