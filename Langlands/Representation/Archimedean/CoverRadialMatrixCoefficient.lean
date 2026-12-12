import Langlands.Representation.Archimedean.CoverOsborneFiniteGeneration
import Langlands.Representation.Archimedean.CoverOppositeCoordinates
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Radial matrix coefficient identities on a finite central cover -/

set_option autoImplicit false

noncomputable section

open Langlands.Archimedean Langlands.LinearLieGroup
open scoped InnerProductSpace Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (hp : IsFiniteCentralCover p)
  (π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p))

local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "D" => R.coverCompactFiniteLieAction p hp π

/-- A Hilbert matrix coefficient, linear in the right compact-finite vector. -/
def coverMatrixCoefficient (g : E) (u : V) : V →ₗ[ℂ] ℂ :=
  (innerSL ℂ (j u)).toLinearMap.comp ((π.action g).toLinearMap.comp j)

omit [IsTopologicalGroup E] in
theorem coverMatrixCoefficient_apply (g : E) (u v : V) :
    R.coverMatrixCoefficient p hp π g u v = ⟪j u, π.action g (j v)⟫_ℂ := rfl

local notation "B" => R.coverMatrixCoefficient p hp π

/-- The orbit derivative for the compact-finite Lie action. -/
theorem hasDerivAt_coverCompactFiniteOrbit (X : R.lieAlgebra) (v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => π.action (R.coverExp p (s • X)) (j v))
      (π.action (R.coverExp p (t • X)) (j (D (1 ⊗ₜ[ℝ] X) v))) t := by
  let := R.coverChartedSpace p hp
  rw [R.coverCompactFiniteLieAction_real p hp π]
  exact R.hasDerivAt_coverExp_orbit p hp π.action (j v) X t v.val.property

theorem hasDerivAt_coverMatrixCoefficient (X : R.lieAlgebra) (u v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => B (R.coverExp p (s • X)) u v)
      (B (R.coverExp p (t • X)) u (D (1 ⊗ₜ[ℝ] X) v)) t :=
  ((innerSL ℂ (j u)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (R.hasDerivAt_coverCompactFiniteOrbit p hp π X v t)

set_option maxHeartbeats 500000 in
/-- Transport a right-hand infinitesimal action in a coefficient to the left-hand
vector using unitarity and the adjoint action. -/
theorem coverMatrixCoefficient_lie_eq_neg (g : E) (X : R.lieAlgebra) (u v : V) :
    B g u (D (1 ⊗ₜ[ℝ] X) v) = -B g (D (1 ⊗ₜ[ℝ] R.adjoint (p g) X) u) v := by
  let Y := R.adjoint (p g) X
  let a := fun t : ℝ => R.coverExp p (t • X)
  let b := fun t : ℝ => R.coverExp p (t • Y)
  have hₐ : a 0 = 1 := by simp [a, R.coverExp_zero p hp]
  have hᵦ : b 0 = 1 := by simp [b, R.coverExp_zero p hp]
  have hconj (t : ℝ) : b t * g = g * a t := by
    dsimp only [b, a, Y]
    rw [← map_smul, R.coverExp_adjoint p hp, mul_assoc, inv_mul_cancel, mul_one]
  have hu : HasDerivAt (fun t => π.action (b t) (j u)) (j (D (1 ⊗ₜ[ℝ] Y) u)) 0 := by
    simpa only [zero_smul, R.coverExp_zero p hp, map_one,
      one_apply_eq_self] using R.hasDerivAt_coverCompactFiniteOrbit p hp π Y u 0
  have hv : HasDerivAt (fun t => π.action g (π.action (a t) (j v)))
      (π.action g (j (D (1 ⊗ₜ[ℝ] X) v))) 0 := by
    have hv₀ := R.hasDerivAt_coverCompactFiniteOrbit p hp π X v 0
    change HasDerivAt (fun t => π.action (a t) (j v))
      (π.action (a 0) (j (D (1 ⊗ₜ[ℝ] X) v))) 0 at hv₀
    rw [hₐ, map_one, one_apply_eq_self] at hv₀
    exact ((π.action g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv₀
  have heq : (fun t => ⟪π.action (b t) (j u), π.action g (π.action (a t) (j v))⟫_ℂ) =
      fun _ => B g u v := by
    funext t
    rw [← mul_apply_eq_comp, ← map_mul, ← hconj, map_mul, mul_apply_eq_comp, π.unitary]
    rfl
  have h := hu.inner ℂ hv
  rw [heq, hₐ, hᵦ, map_one, one_apply_eq_self] at h
  exact eq_neg_of_add_eq_zero_left (h.unique (hasDerivAt_const _ _))

include hp in
/-- The adjoint action of a lifted exponential on a commutator eigenvector is
the corresponding scalar exponential. -/
theorem adjoint_coverExp_smul_of_commutator {H X : R.lieAlgebra} {μ : ℝ}
    (hX : (H : 𝔸) * X - X * H = μ • (X : 𝔸)) (t : ℝ) :
    R.adjoint (p (R.coverExp p (t • H))) X = Real.exp (t * μ) • X := by
  rw [R.project_coverExp p hp]
  apply Subtype.ext
  change ((R.adjoint (R.exp (t • H)) X : R.lieAlgebra) : 𝔸) =
    Real.exp (t * μ) • (X : 𝔸)
  rw [R.coe_adjoint_apply]
  have hu : R.toUnits (R.exp (t • H)) = expUnit 𝔸 (t • (H : 𝔸)) :=
    Units.ext (by rw [R.coe_toUnits_exp, coe_expUnit]; rfl)
  rw [hu]
  simpa only [unitConjugation_apply] using
    ParabolicPair.unitConjugation_expUnit_of_commutator hX t

private theorem commutator_dagger {H X : R.lieAlgebra} {μ : ℝ}
    (hH : R.dagger (H : 𝔸) = H)
    (hX : (H : 𝔸) * X - X * H = μ • (X : 𝔸)) :
    (H : 𝔸) * (R.daggerLie X : 𝔸) - (R.daggerLie X : 𝔸) * H =
      (-μ) • (R.daggerLie X : 𝔸) := by
  have h := congrArg R.dagger hX
  simp only [R.dagger.linear.map_sub, R.dagger.apply_mul, R.dagger.apply_smul, hH] at h
  change (H : 𝔸) * R.dagger (X : 𝔸) - R.dagger (X : 𝔸) * H = (-μ) • R.dagger (X : 𝔸)
  rw [neg_smul, ← h, neg_sub]

private theorem coverMatrixCoefficient_lie_of_eigenvector (g : E) (X : R.lieAlgebra)
    (a : ℝ) (ha : R.adjoint (p g) X = a • X) (u v : V) :
    B g u (D (1 ⊗ₜ[ℝ] X) v) = -(a : ℂ) * B g (D (1 ⊗ₜ[ℝ] X) u) v := by
  rw [R.coverMatrixCoefficient_lie_eq_neg p hp π g X, ha]
  have hs : (1 : ℂ) ⊗ₜ[ℝ] (a • X) = (a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    congr 1
  rw [hs, map_smul, LinearMap.smul_apply, R.coverMatrixCoefficient_apply, map_smul,
    inner_smul_left, Complex.conj_ofReal, neg_mul, R.coverMatrixCoefficient_apply]

/-- A commutator root direction on the right can be transported to the same
direction on the left with its exponential factor. -/
theorem coverMatrixCoefficient_root (H X : R.lieAlgebra) (μ t : ℝ)
    (hX : (H : 𝔸) * X - X * H = μ • (X : 𝔸)) (u v : V) :
    B (R.coverExp p (t • H)) u (D (1 ⊗ₜ[ℝ] X) v) =
      -(Real.exp (t * μ) : ℂ) * B (R.coverExp p (t • H)) (D (1 ⊗ₜ[ℝ] X) u) v :=
  R.coverMatrixCoefficient_lie_of_eigenvector p hp π _ X _
    (R.adjoint_coverExp_smul_of_commutator p hp hX t) u v

set_option maxHeartbeats 500000 in
/-- On a split ray a right root action is a combination of left and right
actions of the skew-symmetrized root direction. -/
theorem coverMatrixCoefficient_root_compact (H X : R.lieAlgebra) (μ t : ℝ)
    (hH : R.dagger (H : 𝔸) = H)
    (hX : (H : 𝔸) * X - X * H = μ • (X : 𝔸)) (u v : V) :
    let c : ℂ := Real.exp (t * μ)
    let K := X - R.daggerLie X
    let g := R.coverExp p (t • H)
    (1 - c ^ 2) * B g u (D (1 ⊗ₜ[ℝ] X) v) =
      -c * B g (D (1 ⊗ₜ[ℝ] K) u) v - c ^ 2 * B g u (D (1 ⊗ₜ[ℝ] K) v) := by
  let c : ℂ := Real.exp (t * μ)
  let g := R.coverExp p (t • H)
  change (1 - c ^ 2) * B g u (D (1 ⊗ₜ[ℝ] X) v) =
    -c * B g (D (1 ⊗ₜ[ℝ] (X - R.daggerLie X)) u) v -
      c ^ 2 * B g u (D (1 ⊗ₜ[ℝ] (X - R.daggerLie X)) v)
  have hX' : B g u (D (1 ⊗ₜ[ℝ] X) v) = -c * B g (D (1 ⊗ₜ[ℝ] X) u) v :=
    R.coverMatrixCoefficient_root p hp π H X μ t hX u v
  have hY := R.coverMatrixCoefficient_root p hp π H (R.daggerLie X) (-μ) t
    (R.commutator_dagger hH hX) u v
  have hY' : c ^ 2 * B g u (D (1 ⊗ₜ[ℝ] R.daggerLie X) v) =
      -c * B g (D (1 ⊗ₜ[ℝ] R.daggerLie X) u) v := by
    change B g u (D (1 ⊗ₜ[ℝ] R.daggerLie X) v) =
      -(Real.exp (t * -μ) : ℂ) * B g (D (1 ⊗ₜ[ℝ] R.daggerLie X) u) v at hY
    rw [hY, mul_neg, Real.exp_neg, Complex.ofReal_inv]
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    change c ^ 2 * (-c⁻¹ * B g (D (1 ⊗ₜ[ℝ] R.daggerLie X) u) v) = _
    field_simp
  have hsub (u₁ u₂ w : V) : B g (u₁ - u₂) w = B g u₁ w - B g u₂ w := by
    simp only [R.coverMatrixCoefficient_apply, map_sub, inner_sub_left]
  simp only [TensorProduct.tmul_sub, map_sub, LinearMap.sub_apply, hsub]
  linear_combination hX' - hY'

end Langlands.RealReductive.RealReductiveGroup
