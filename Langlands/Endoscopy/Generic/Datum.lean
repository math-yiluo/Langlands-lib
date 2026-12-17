import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.Rational.SemistandardIntersection
import Langlands.GroupScheme.Rational.Characters
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Representatives of Whittaker data on groups of rational points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Generic
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

universe u g

local instance pointTopology {F : Type u} [Field F] [TopologicalSpace F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

/-- A rational Borel of a connected reductive group, together with a topological
group model of its ambient rational points. -/
structure RationalBorel (F : Type u) [Field F] [TopologicalSpace F]
    (X : Type g) [Group X] [TopologicalSpace X] where
  G : GroupScheme (Spec (CommRingCat.of F))
  reductive : IsConnectedReductive G
  [affine : IsAffine G.X.left]
  points : rationalPoints G ≃ₜ* X
  B : GroupScheme (Spec (CommRingCat.of F))
  i : B ⟶ G
  borel : IsGeometricBorelSubgroup i
  N : GroupScheme (Spec (CommRingCat.of F))
  n : N ⟶ B
  radical : IsGeometricUnipotentRadical n

attribute [instance] RationalBorel.affine

namespace RationalBorel

variable {F : Type u} [Field F] [TopologicalSpace F]
    {X : Type g} [Group X] [TopologicalSpace X] (D : RationalBorel F X)

/-- The Borel subgroup in the chosen point model. -/
def subgroup : Subgroup X :=
  (D.points.toMulEquiv.toMonoidHom.comp (rationalPoints.map D.i)).range

/-- The rational points of the unipotent radical in the same model. -/
def U : Subgroup X :=
  (D.points.toMulEquiv.toMonoidHom.comp (rationalPoints.map (D.n ≫ D.i))).range

/-- The stabilizer of the character in the Borel is the product of the
center and the unipotent radical. -/
def Nondegenerate (χ : D.U →* ℂˣ) : Prop :=
  ∀ b : D.subgroup,
    (∀ x y : D.U, y.val = b.val * x.val * b.val⁻¹ → χ y = χ x) ↔
      ∃ z : Subgroup.center X, ∃ n : D.U, b.val = z.val * n.val

end RationalBorel

/-- A representative of a Whittaker datum over a topological field. -/
structure WhittakerDatum (F : Type u) [Field F] [TopologicalSpace F]
    (X : Type g) [Group X] [TopologicalSpace X] extends RationalBorel F X where
  χ : toRationalBorel.U →* ℂˣ
  continuous : Continuous χ
  unitary : ∀ x, ‖(χ x : ℂ)‖ = 1
  nondegenerate : toRationalBorel.Nondegenerate χ

end Langlands.Endoscopy.Generic
