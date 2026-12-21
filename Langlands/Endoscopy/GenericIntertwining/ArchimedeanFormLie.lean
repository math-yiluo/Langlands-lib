import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalGroups
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGradings

/-! # Infinitesimal form equations and diagonal gradings -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup
open SelfDualBlocks EvenOrthogonal.MatrixModel
open scoped _root_.Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace IsometryModel

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology ℝ A]
  {U : Subgroup Aˣ} (M : IsometryModel U)

theorem lie_iff (X : A) : X ∈ M.full.lieAlgebra ↔
    M.form X * (M.gram : A) + (M.gram : A) * X = 0 := by
  rw [RealReductiveGroup.mem_lieAlgebra]
  constructor
  · intro h
    have he : (fun t : ℝ => NormedSpace.exp (t • M.form X) * (M.gram : A) *
        NormedSpace.exp (t • X)) = fun _ => (M.gram : A) := by
      funext t
      obtain ⟨g, hg⟩ := h t
      have hm := (M.mem _).mp g.property
      change (g.val : A) = _ at hg
      rw [hg, involution_apply_exp, map_smul] at hm
      exact hm
    have hd := ((hasDerivAt_exp_smul_const (M.form X) (0 : ℝ)).mul_const (M.gram : A)).mul
      (hasDerivAt_exp_smul_const X 0)
    change HasDerivAt (fun t : ℝ => NormedSpace.exp (t • M.form X) * (M.gram : A) *
      NormedSpace.exp (t • X)) _ _ at hd
    rw [he] at hd
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] using
      hd.unique (hasDerivAt_const (0 : ℝ) (M.gram : A))
  · intro h t
    have hc : SemiconjBy (M.gram : A) (t • X) (-(t • M.form X)) := by
      change (M.gram : A) * (t • X) = -(t • M.form X) * (M.gram : A)
      rw [neg_mul, mul_smul_comm, smul_mul_assoc, ← smul_neg]
      exact congrArg (t • ·) (eq_neg_of_add_eq_zero_right h)
    have hm : expUnit A (t • X) ∈ U := by
      rw [M.mem, coe_expUnit, involution_apply_exp, map_smul]
      let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
      simpa only [neg_neg] using hc.exp_neg_mul_mul_exp_eq_self
    exact ⟨⟨_, hm⟩, rfl⟩

theorem realize_lie (T : Subgroup Aˣ) (hle : T ≤ U) (ho : IsOpen {g : U | (g : Aˣ) ∈ T})
    (hd : ∀ g ∈ T, M.dagger.units g ∈ T) :
    (M.realize T hle ho hd).lieAlgebra = M.full.lieAlgebra := (M.inclusion T hle ho hd).lie_eq

end IsometryModel

namespace ClassicalForm

variable {N : ℕ} {K : Type u} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G}

/-- Coordinates for the Lie equation of a form with one nonzero entry in each row and column. -/
structure FormLie (R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G) where
  p : Equiv.Perm (Fin N)
  invol : Function.Involutive p
  c : Fin N → Kˣ
  σ : K ≃ₐ[ℝ] K
  dagger : R.dagger = AlgebraInvolution.ofStar
  mem : ∀ X, X ∈ R.lieAlgebra ↔ ∀ i j,
    σ (X (p j) (p i)) * (c j : K) + (c i : K) * X i j = 0

namespace FormLie

/-- Read the infinitesimal equation in row `p i`, column `j`. -/
def ofModel (R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G)
    {U : Subgroup (GeneralLinear N K)} (M : IsometryModel U)
    (hl : R.lieAlgebra = M.full.lieAlgebra) (hd : R.dagger = AlgebraInvolution.ofStar)
    (p : Equiv.Perm (Fin N)) (hi : Function.Involutive p) (c : Fin N → Kˣ) (σ : K ≃ₐ[ℝ] K)
    (hg : M.gram = monomial p c) (hf : ∀ X i j, M.form X i j = σ (X j i)) : FormLie R where
  p := p
  invol := hi
  c := c
  σ := σ
  dagger := hd
  mem X := by
    rw [hl, M.lie_iff, hg]
    have he (i j : Fin N) :
        (M.form X * (monomial p c).val + (monomial p c).val * X) (p i) j =
          σ (X (p j) (p i)) * (c j : K) + (c i : K) * X i j := by
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (p j)]
      · rw [Finset.sum_eq_single i, hf, monomial_apply, monomial_apply, ite_eq_left rfl,
          ite_eq_left rfl]
        · intro k _ hk
          rw [monomial_apply, ite_eq_right (p.injective.ne (Ne.symm hk)), zero_mul]
        · simp
      · intro k _ hk
        rw [monomial_apply, ite_eq_right hk, mul_zero]
      · simp
    constructor
    · intro h i j
      rw [← he, h, Matrix.zero_apply]
    · intro h
      ext k j
      obtain ⟨i, rfl⟩ := p.surjective k
      rw [he, h, Matrix.zero_apply]

variable (F : FormLie R)

/-- Real diagonal grading with opposite weights on paired coordinates. -/
def grading (d : Fin N → ℝ) (hd : ∀ i, d (F.p i) = -d i) : SmoothModel.Grading R where
  elem := Matrix.diagonal fun i => (algebraMap ℝ K) (d i)
  lie := by
    rw [F.mem]
    intro i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hd, map_neg, map_neg,
        AlgEquiv.commutes, neg_mul, mul_comm, neg_add_cancel]
    · rw [Matrix.diagonal_apply_ne _ (F.p.injective.ne (Ne.symm hij)),
        Matrix.diagonal_apply_ne _ hij, map_zero, zero_mul, mul_zero, add_zero]
  fixed := by
    rw [F.dagger]
    change (Matrix.diagonal fun i => (algebraMap ℝ K) (d i))ᴴ = _
    ext i j
    by_cases h : i = j <;> simp [h, Ne.symm, RCLike.algebraMap_eq_ofReal]

end FormLie
end ClassicalForm
end Langlands.Endoscopy.GenericIntertwining
