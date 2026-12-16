import Langlands.GroupScheme.AffineStabilizers
import Langlands.AlgebraicGeometry.SchemePureDimensionFibers
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Basic

/-! # Geometry of weak abelian fibrations -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped ENat

namespace Langlands.Ngo.Support

open GroupScheme Langlands.AlgebraicGeometry.SchemeFiberGeometry

/-- The geometric conditions of §§7.1.1–3, before imposing Tate polarizability.
Every fibre of the proper morphism has dimension `d`. -/
def WeakAbelianFibrationGeometry {S : Scheme.{u}} (P : CommGroupScheme S)
    (M : Over S) (a : SchemeAction P.toGrp M) (d : ℕ) : Prop :=
  IsProper M.hom ∧ (∀ s : S, topologicalKrullDim (M.hom.fiber s) = (d : WithBot ℕ∞)) ∧
    SmoothOfRelativeDimension d P.X.hom ∧ a.HasAffineStabilizers

/-- The projective pure relative dimension version of the geometric conditions
for §7.2. Surjectivity expresses nonemptiness of every fibre. -/
def ProjectivePureFibrationGeometry {S : Scheme.{u}} (P : CommGroupScheme S)
    (M : Over S) (a : SchemeAction P.toGrp M) (d : ℕ) : Prop :=
  StacksIsProjective M.hom ∧ Surjective M.hom ∧ HasPureDimensionFibers d M.hom ∧
    SmoothOfRelativeDimension d P.X.hom ∧ a.HasAffineStabilizers

/-- Relationship between the two sets of geometric conditions, stability
under arbitrary pullback, and the dimension normalization for §7.3. -/
def FibrationGeometryStatement : Prop :=
  ∀ (S : Scheme.{u}) (P : CommGroupScheme S) (M : Over S) (a : SchemeAction P.toGrp M) (d : ℕ),
    (ProjectivePureFibrationGeometry P M a d ↔
      WeakAbelianFibrationGeometry P M a d ∧ StacksIsProjective M.hom ∧
        HasPureDimensionFibers d M.hom) ∧
    (∀ (T : Scheme.{u}) (b : T ⟶ S),
      (WeakAbelianFibrationGeometry P M a d →
        WeakAbelianFibrationGeometry ((CommGroupScheme.baseChange b).obj P)
          ((Over.pullback b).obj M) (Lie.pullAction b a) d) ∧
      (ProjectivePureFibrationGeometry P M a d →
        ProjectivePureFibrationGeometry ((CommGroupScheme.baseChange b).obj P)
          ((Over.pullback b).obj M) (Lie.pullAction b a) d)) ∧
    (ProjectivePureFibrationGeometry P M a d → ∀ (k : Type u) [Field k]
      (p : S ⟶ Spec (CommRingCat.of k)), LocallyOfFiniteType p → QuasiCompact p →
        topologicalKrullDim M.left = topologicalKrullDim S + (d : WithBot ℕ∞))

end Langlands.Ngo.Support
