import Langlands.Endoscopy.LieGlobal.LieOrbit
import Langlands.BaseChange.OrbitalIntegral

/-! # Stabilizer volumes and orbital integrals in the norm-one group -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme QuotientIntegration BaseChange

universe u

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]

/-- The full stabilizer of the diagonal Lie vector inside the norm-one group. -/
def adelicLieStabilizer (X : Additive (lieKernel G k)) : Subgroup (normOneSubgroup k G) where
  carrier := {g | adjoint G (Adeles k) g.val (lieKernelMapLinear G (Algebra.ofId k (Adeles k)) X) =
    lieKernelMapLinear G (Algebra.ofId k (Adeles k)) X}
  one_mem' := by simp only [Set.mem_ofPred_eq, Subgroup.coe_one, map_one]; rfl
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, map_mul, Module.End.mul_apply] at ha hb ⊢
    rw [hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_inv] at ha ⊢
    have h := congrArg (adjoint G (Adeles k) a.val⁻¹) ha
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h
    exact h.symm

variable [LocallyOfFiniteType G.X.hom]

section Measures

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- A common stabilizer measure for the two stages of orbital integration. -/
structure LieOrbitalMeasures (X : Additive (lieKernel G k)) where
  stabilizer : Measure (adelicLieStabilizer X)
  rightInvariant : stabilizer.IsMulRightInvariant
  finiteOnCompacts : IsFiniteMeasureOnCompacts stabilizer
  openPos : stabilizer.IsOpenPosMeasure
  orbital : Measure (LeftQuotient (adelicLieStabilizer X))
  rational : Measure (LeftQuotient ((principalLieStabilizer X).subgroupOf (adelicLieStabilizer X)))
  orbital_compatible :
    letI := rightInvariant
    IsCompatible (adelicLieStabilizer X) Measure.haar stabilizer orbital
  rational_compatible :
    IsCompatible ((principalLieStabilizer X).subgroupOf (adelicLieStabilizer X))
      stabilizer Measure.count rational

variable {X : Additive (lieKernel G k)} (M : LieOrbitalMeasures X)
  (f : Additive (lieKernel G (Adeles k)) → ℂ)

/-- Absolute convergence on the full stabilizer quotient. -/
def LieOrbitalMeasures.Converges : Prop :=
  Integrable (fun q => conjugateValue q.out.val⁻¹ f X) M.orbital

/-- The orbital integral before the volume factor. -/
def LieOrbitalMeasures.integral : ℂ :=
  ∫ q, conjugateValue q.out.val⁻¹ f X ∂M.orbital

/-- The contribution of this rational class. -/
def LieOrbitalMeasures.term : ℂ :=
  ((M.rational Set.univ).toReal : ℂ) * M.integral f

end Measures

/-- Descent for an individual rational orbit, with existence of measures
for commutative stabilizers and a formula valid for every compatible choice. -/
def LieOrbitalStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {n : ℕ} (c : Lie.FiniteCoordinates G n) (X : Additive (lieKernel G k)),
    IsClosed (adelicLieStabilizer X : Set (normOneSubgroup k G)) ∧
    principalLieStabilizer X = rationalNormOneSubgroup k G ⊓ adelicLieStabilizer X ∧
    ((∀ a b : adelicLieStabilizer X, a * b = b * a) → Nonempty (LieOrbitalMeasures X)) ∧
    ∀ (M : LieOrbitalMeasures X) (f : Additive (lieKernel G (Adeles k)) → ℂ),
      IsLieSchwartz c f →
      Integrable (fun q => conjugateValue q.out.val⁻¹ f X) (lieOrbitMeasure X) →
      ((∃ g : normOneSubgroup k G, conjugateValue g.val⁻¹ f X ≠ 0) →
        M.rational Set.univ ≠ ⊤) ∧
      M.Converges f ∧
      (∫ q, conjugateValue q.out.val⁻¹ f X ∂lieOrbitMeasure X) = M.term f

end Langlands.Endoscopy.LieGlobal
