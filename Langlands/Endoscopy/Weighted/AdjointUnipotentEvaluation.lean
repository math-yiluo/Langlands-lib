import Langlands.Endoscopy.Weighted.AdjointUnipotentExpansion
import Langlands.GroupScheme.Dynamic.UnipotentRationalFiltration
import Langlands.GroupScheme.Rational.TorusCoordinateWeights
import Langlands.GroupScheme.Lie.CocharacterGrading
import Langlands.GroupScheme.Lie.HomogeneousBasis

/-! # Evaluation of adjoint coordinates on rational and first-order points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent.Expansion

open Dynamic.GradedCoordinates

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {H G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {d : ℕ}

/-- The infinitesimal coefficient of conjugation by the image of `z` is the coordinate
of the bracket with `dι z` on the left. -/
theorem eval_tangent [IsAffineHom H.X.hom] [LocallyOfFiniteType G.X.hom]
    (ι : H ⟶ G) (c : Lie.FiniteCoordinates G d) (z : Additive (lieKernel H k))
    (Y : Additive (lieKernel G k)) (i : Fin d) :
    (c.equiv (dualTest k) (adjoint G (DualNumber k) (z.toMul.val ≫ ι.hom.hom)
      (lieKernelMapLinear G (Algebra.ofId k (DualNumber k)) Y)) i).snd =
      c.equiv (baseTest k) ⁅Lie.targetMapLinear ι k z, Y⁆ i := by
  have h := Lie.equiv_adjoint_constant c Y.toMul (Lie.targetMapLinear ι k z).toMul
  refine (congrArg (fun v : Fin d → DualNumber k => (v i).snd) h).trans ?_
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  exact congrFun (Lie.adjointDifferentialLieHom_apply_bracket c (Lie.targetMapLinear ι k z) Y) i

/-- Over the base field the same adjoint coordinates evaluate the rational action. -/
theorem eval_rational (ι : H ⟶ G) (c : Lie.FiniteCoordinates G d) (u : rationalPoints H)
    (Y : Additive (lieKernel G k)) (i : Fin d) :
    c.equiv (baseTest k) (adjoint G k (AffineWeil.sectionsCoeffEquiv k H u ≫ ι.hom.hom)
      (lieKernelMapLinear G (Algebra.ofId k k) Y)) i =
      c.equiv (baseTest k) (rationalPoints.map ι u • Y) i := by
  have h : lieKernelMapLinear G (Algebra.ofId k k) Y = Y := by
    apply (c.equiv (baseTest k)).injective
    exact c.naturality (CommAlgCat.ofHom (Algebra.ofId (CommRingCat.of k) k)) Y
  rw [h, ← AffineWeil.sectionsCoeffEquiv_target]
  rfl

end Langlands.Endoscopy.Weighted.GradedNilpotent.Expansion
