import Langlands.Endoscopy.LieGlobal.LieTheta

/-! # Unfolding the adelic Lie sum by rational conjugacy classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme

universe u v

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]

/-- Rational points fixing the given Lie vector. -/
def rationalLieStabilizer (X : Additive (lieKernel G k)) :
    Subgroup (RationalGroupPoints k G) where
  carrier := {a | adjoint G k a X = X}
  one_mem' := by change adjoint G k 1 X = X; rw [map_one]; rfl
  mul_mem' {a b} ha hb := by
    change adjoint G k (a * b) X = X
    rw [map_mul, Module.End.mul_apply, show adjoint G k b X = X from hb]
    exact ha
  inv_mem' {a} ha := by
    change adjoint G k a⁻¹ X = X
    calc
      _ = adjoint G k a⁻¹ (adjoint G k a X) :=
        congrArg (adjoint G k a⁻¹) (show adjoint G k a X = X from ha).symm
      _ = X := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

/-- Principal stabilizer in the norm-one adelic group. -/
def principalLieStabilizer (X : Additive (lieKernel G k)) :
    Subgroup (normOneSubgroup k G) :=
  (rationalLieStabilizer X).map (rationalNormOne k G)

variable [LocallyOfFiniteType G.X.hom]

/-- Quotient of norm-one Haar measure by the discrete rational stabilizer. -/
def lieOrbitMeasure (X : Additive (lieKernel G k)) :
    Measure (LeftCosetSpace (principalLieStabilizer X)) :=
  LeftCosetSpace.haarQuotientMeasure (principalLieStabilizer X)
    ((isDiscrete_rationalNormOneSubgroup k G).mono
      ((rationalLieStabilizer X).map_le_range (rationalNormOne k G)))

/-- Absolute convergence of the theta integral allows unfolding by any
choice of rational adjoint orbit representatives. -/
def LieOrbitStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {n : ℕ} (c : Lie.FiniteCoordinates G n)
    {f : Additive (lieKernel G (Adeles k)) → ℂ}, IsLieSchwartz c f →
    Integrable (lieThetaAbs f) (normOneRationalQuotientHaarMeasure k G) →
    ∀ {B : Type v} (π : Additive (lieKernel G k) → B)
      (r : B → Additive (lieKernel G k)),
      (∀ X b, π X = b ↔ ∃ a : RationalGroupPoints k G, adjoint G k a (r b) = X) →
      (∀ b, Integrable (fun q : LeftCosetSpace (principalLieStabilizer (r b)) =>
          conjugateValue q.out.val⁻¹ f (r b)) (lieOrbitMeasure (r b))) ∧
      HasSum (fun b => ∫ q, conjugateValue q.out.val⁻¹ f (r b) ∂lieOrbitMeasure (r b))
        (∫ z, lieTheta f z ∂normOneRationalQuotientHaarMeasure k G)

end Langlands.Endoscopy.LieGlobal
