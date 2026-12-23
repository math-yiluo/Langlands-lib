import Langlands.Stabilization.Local.WeightedReal.Equisingular
import Langlands.GroupScheme.Dynamic.GeneralLinearRationalPoints
import Langlands.GroupScheme.GeneralLinearContragredient
import Langlands.GroupScheme.GeneralLinearSmoothProof

/-! # The pinned twist of `GL₂` over `ℝ` -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.QuotientIntegration
open SimultaneousTransfer Langlands.GMFamily
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.PinnedGL

/-- The general linear group scheme `GL₂` over `ℝ`. -/
abbrev group : GroupScheme (Spec (CommRingCat.of ℝ)) :=
  GeneralLinear.groupScheme (Fin 2) (CommRingCat.of ℝ)

/-- `GL₂` is locally of finite type over `ℝ`. -/
theorem locallyOfFiniteType : LocallyOfFiniteType group.X.hom := by
  have := GeneralLinear.smoothStatement (Fin 2) (CommRingCat.of ℝ)
  infer_instance

attribute [local instance] locallyOfFiniteType

/-- The scheme underlying `GL₂` is affine. -/
theorem isAffine : IsAffine group.X.left := GeneralLinear.isAffine_groupScheme (Fin 2) _

attribute [local instance] isAffine

/-- The real points of `GL₂` as invertible real `2 × 2` matrices. -/
abbrev points : rationalPoints group ≃* GL (Fin 2) ℝ :=
  GeneralLinear.rationalPointsEquiv 2 (CommRingCat.of ℝ)

/-- The alternating matrix `J = [[0, 1], [-1, 0]]` of the pinned twist. -/
def J : GL (Fin 2) ℝ where
  val := !![0, 1; -1, 0]
  inv := !![0, -1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The pinned automorphism `θ(g) = J ᵗg⁻¹ J⁻¹` of `GL₂`: the transpose
inverse followed by the inner automorphism of the real point `J`. -/
def twist : group ≅ group :=
  adjointAt (GeneralLinear.contragredientIso (Fin 2) (CommRingCat.of ℝ)) (points.symm J)

/-- The upper triangular unipotent matrix `[[1, b], [0, 1]]`. -/
def upper (b : ℝ) : GL (Fin 2) ℝ where
  val := !![1, b; 0, 1]
  inv := !![1, -b; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The central real point `c · 1` of `GL₂`. -/
def centralPoint (c : ℝˣ) : rationalPoints group :=
  points.symm (Units.map (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ)).toMonoidHom c)

/-- The pinned twist of `GL₂(ℝ)` and its twisted centralizer at the origin.

1. On real points the twist is `g ↦ J ᵗg⁻¹ J⁻¹`.
2. It preserves the standard pinning: upper triangular matrices, diagonal
   matrices, and each unipotent `[[1, b], [0, 1]]`.
3. Twisted conjugation of the origin is `x⁻¹ θ(x) = det(x)⁻¹ · 1`, so the
   twisted class of the origin is the set of central points.
4. The twisted centralizer of the origin is the symplectic group of `J`,
   `{x | x J ᵗx = J}`, which is `SL₂(ℝ)`.
5. For a chart of the full Levi space with origin `1`, every
   representing centralizer of the origin, all heights and every character
   `ω` trivial on the neutral centralizer, the density of the equisingular
   weighted integral at the coset of `x` is
   `ω(x) f(det(x)⁻¹ · 1) v(x)`. -/
def PinnedGLCheckStatement : Prop :=
  (∀ x : rationalPoints group,
    points (rationalPoints.map twist.hom x) =
      J * GeneralLinear.matrixContragredient (Fin 2) ℝ (points x) * J⁻¹) ∧
  (∀ x : rationalPoints group, ((points x : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) →
    (points (rationalPoints.map twist.hom x) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) ∧
  (∀ x : rationalPoints group, ((points x : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0) →
    ((points x : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) →
    (points (rationalPoints.map twist.hom x) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
    (points (rationalPoints.map twist.hom x) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) ∧
  (∀ b : ℝ, rationalPoints.map twist.hom (points.symm (upper b)) = points.symm (upper b)) ∧
  (∀ x : rationalPoints group,
    (rationalTwist twist).conj x 1 = centralPoint (Matrix.GeneralLinearGroup.det (points x))⁻¹) ∧
  (∀ x : rationalPoints group, x ∈ (rationalTwist twist).centralizer 1 ↔
    (points x : Matrix (Fin 2) (Fin 2) ℝ) * (J : Matrix (Fin 2) (Fin 2) ℝ) *
      (points x : Matrix (Fin 2) (Fin 2) ℝ).transpose = (J : Matrix (Fin 2) (Fin 2) ℝ)) ∧
  (∀ x : rationalPoints group, x ∈ (rationalTwist twist).centralizer 1 ↔
    (points x : Matrix (Fin 2) (Fin 2) ℝ).det = 1) ∧
  ∀ (D : LeviChart twist twist), D.z = 1 →
    ∀ (C : RealCentralizer twist 1)
      (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (R : Finset E) (a : Submodule ℝ E)
      (A : RealParabolicHeights D R a) (dV : Measure (relativeSpace R a)) [dV.IsAddHaarMeasure]
      (ω : rationalPoints group →* ℂˣ), D.stabilizer C ≤ ω.ker →
      ∀ (f : rationalPoints group → ℂ) (x : rationalPoints group),
        equisingularDensity A dV C ω f (Quotient.mk _ x) =
          (ω x : ℂ) * f (centralPoint (Matrix.GeneralLinearGroup.det (points x))⁻¹) *
            (A.orbitWeight dV C (Quotient.mk _ x) : ℂ)

end Langlands.Stabilization.Local.WeightedReal.PinnedGL
