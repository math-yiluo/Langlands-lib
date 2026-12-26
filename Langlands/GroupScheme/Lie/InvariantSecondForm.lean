import Langlands.Algebra.SymmetricAlgebraJet
import Langlands.Ngo.ChevalleyRestriction
import Langlands.GroupScheme.Lie.VectorSchemeProof
import Langlands.GroupScheme.Lie.AdjointDominance
import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Langlands.GroupScheme.Lie.FieldAlgebraLie

/-! # The second-order form of a function on the Lie algebra

For a function `Φ` on the Lie algebra of an affine group scheme `G`, `form G Φ A x y` is the
coefficient of `ε₁ ε₂` in `Φ (ε₁ x + ε₂ y)` over `A[ε₁, ε₂] / (ε₁², ε₂²)`. It is a symmetric
bilinear form, natural in `A` (`form_naturality`). If `Φ` is invariant under the adjoint action,
the form is invariant under the adjoint action (`form_adjoint`) and, over a field, under the
bracket (`form_lie`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.Lie.InvariantSecondForm

open Langlands.Algebra.SymmetricAlgebraJet TrivSqZeroExt

set_option synthInstance.maxHeartbeats 200000

section Ring

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]
  (Φ : functionAlgebra G)

/-- The second-order form of `Φ` on tangent vectors with coefficients in `A`. -/
def form (A : Type u) [CommRing A] [Algebra R A] :
    LinearMap.BilinForm A (Additive (lieKernel G A)) :=
  secondForm Φ (kernelFunctional G A).toLinearMap

theorem form_apply (A : Type u) [CommRing A] [Algebra R A] (x y : Additive (lieKernel G A)) :
    form G Φ A x y = secondCoeff Φ (kernelFunctional G A x) (kernelFunctional G A y) := rfl

theorem form_isSymm (A : Type u) [CommRing A] [Algebra R A] :
    LinearMap.BilinForm.IsSymm (form G Φ A) :=
  secondForm_isSymm Φ _

variable {A : Type u} [CommRing A] [Algebra R A] {B : Type u} [CommRing B] [Algebra R B]

/-- The form commutes with every change of test algebra. -/
theorem form_naturality (f : A →ₐ[R] B) (x y : Additive (lieKernel G A)) :
    f (form G Φ A x y) =
      form G Φ B (lieKernelMapLinear G f x) (lieKernelMapLinear G f y) := by
  rw [form_apply, form_apply, map_secondCoeff]
  exact congrArg₂ (secondCoeff Φ) (kernelFunctional_naturality G f x).symm
    (kernelFunctional_naturality G f y).symm

variable (A) in
/-- The constant inclusion `A → A[ε₁, ε₂]`. -/
def inclusion : A →ₐ[R] Test A :=
  (inlAlgHom R (DualNumber A) (DualNumber A)).comp (inlAlgHom R A A)

variable (A) in
/-- The first infinitesimal `ε₁`. -/
def firstUnit : Test A := inl (inr 1)

variable (A) in
/-- The second infinitesimal `ε₂`. -/
def secondUnit : Test A := inr (inl 1)

/-- The tangent vector `ε₁ u + ε₂ v` over `A[ε₁, ε₂]`. -/
def jet (u v : Additive (lieKernel G A)) : Additive (lieKernel G (Test A)) :=
  firstUnit A • lieKernelMapLinear G (inclusion A) u +
    secondUnit A • lieKernelMapLinear G (inclusion A) v

set_option maxHeartbeats 2000000 in
theorem kernelFunctional_jet (u v : Additive (lieKernel G A)) :
    kernelFunctional G (Test A) (jet G u v) =
      firstSecond (kernelFunctional G A u) (kernelFunctional G A v) := by
  have h1 := kernelFunctional_naturality (B := Test A) G (inclusion A) u
  have h2 := kernelFunctional_naturality (B := Test A) G (inclusion A) v
  rw [jet, LinearEquiv.map_add, LinearEquiv.map_smul, LinearEquiv.map_smul]
  change firstUnit A • kernelFunctional G (Test A) (Additive.ofMul _) +
    secondUnit A • kernelFunctional G (Test A) (Additive.ofMul _) = _
  rw [h1, h2]
  ext m <;> simp [firstUnit, secondUnit, inclusion]

theorem evaluation_jet (u v : Additive (lieKernel G A)) :
    evaluation G (Test A) (jet G u v) Φ =
      taylor (kernelFunctional G A u) (kernelFunctional G A v) Φ := by
  rw [evaluation_apply, kernelFunctional_jet]
  rfl

set_option maxHeartbeats 2000000 in
theorem adjoint_jet (g : AffinePoints G A) (x y : Additive (lieKernel G A)) :
    adjoint G (Test A) (affineMap G (inclusion A) g) (jet G x y) =
      jet G (adjoint G A g x) (adjoint G A g y) := by
  unfold jet
  rw [LinearMap.map_add]
  rw [LinearMap.map_smul]
  rw [LinearMap.map_smul]
  rw [adjoint_naturality, adjoint_naturality]

/-- An adjoint-invariant function gives an adjoint-invariant form. -/
theorem form_adjoint (hΦ : Φ ∈ Ngo.adjointInvariants G) (g : AffinePoints G A)
    (x y : Additive (lieKernel G A)) :
    form G Φ A (adjoint G A g x) (adjoint G A g y) = form G Φ A x y := by
  have h := hΦ (Test A) (affineMap G (inclusion A) g) (jet G x y)
  rw [adjoint_jet, evaluation_jet, evaluation_jet] at h
  exact congrArg (fun t : Test A => t.snd.snd) h

end Ring

section Field

variable {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
  [IsAffineHom G.X.hom] (Φ : functionAlgebra G)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The first-order point of `u` acts on a constant vector `x` by `x + ε [u, x]`. -/
theorem adjoint_firstOrder [LocallyOfFiniteType G.X.hom] (u x : Additive (lieKernel G k)) :
    adjoint G (DualNumber k) u.toMul.val
        (lieKernelMapLinear G (Algebra.ofId k (DualNumber k)) x) =
      lieKernelMapLinear G (Algebra.ofId k (DualNumber k)) x +
        (inr 1 : DualNumber k) • lieKernelMapLinear G (Algebra.ofId k (DualNumber k)) ⁅u, x⁆ := by
  let c := finiteCoordinates G
  let e := c.equiv (CommAlgCat.of (CommRingCat.of k) k)
  have hb : adjointDifferentialFamily c u (e x) = e ⁅u, x⁆ :=
    adjointDifferentialLieHom_apply_bracket c u x
  have ht : e.symm (adjointDifferentialFamily c u (e x)) = ⁅u, x⁆ := by
    rw [hb, LinearEquiv.symm_apply_apply]
  refine (adjoint_constant_eq c x.toMul u.toMul).trans ?_
  exact congrArg (fun y => lieKernelMapLinear G (Algebra.ofId k (DualNumber k)) x +
    (inr 1 : DualNumber k) • lieKernelMapLinear G (Algebra.ofId k (DualNumber k)) y) ht

set_option maxHeartbeats 2000000 in
/-- An adjoint-invariant function gives a form invariant under the bracket. -/
theorem form_lie [LocallyOfFiniteType G.X.hom] (hΦ : Φ ∈ Ngo.adjointInvariants G)
    (z x y : Additive (lieKernel G k)) :
    form G Φ k ⁅z, x⁆ y + form G Φ k x ⁅z, y⁆ = 0 := by
  have h := form_adjoint G Φ hΦ z.toMul.val
    (lieKernelMapLinear G (Algebra.ofId k (DualNumber k)) x)
    (lieKernelMapLinear G (Algebra.ofId k (DualNumber k)) y)
  rw [adjoint_firstOrder G z x, adjoint_firstOrder G z y] at h
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [← form_naturality, ← form_naturality, ← form_naturality, ← form_naturality] at h
  have h2 := congrArg TrivSqZeroExt.snd h
  simp [TrivSqZeroExt.algebraMap_eq_inl] at h2
  linear_combination h2

end Field

end Langlands.GroupScheme.Lie.InvariantSecondForm
