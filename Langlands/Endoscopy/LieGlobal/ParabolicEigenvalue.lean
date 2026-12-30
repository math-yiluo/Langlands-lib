import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.GroupScheme.Rational.StandardParabolic
import Langlands.GroupScheme.Reductive.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Rational tangent obstruction to containment in a proper parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme
open scoped GroupScheme.Lie.FieldLie

universe u

/-- Tangent conditions used to rule out a contribution from a proper
rational parabolic in the chamber estimate. -/
def HasEllipticSpectrum {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (X : Additive (lieKernel G k)) : Prop :=
  (LieAlgebra.ad k _ X).IsSemisimple ∧
    ∀ Y : Additive (lieKernel G k), ⁅X, Y⁆ = 0 →
      ∀ a : k, (LieAlgebra.ad k _ Y).HasEigenvalue a → a = 0

/-- The tangent conditions exclude membership in the Lie algebra of
every proper standard parabolic. -/
def ParabolicEigenvalueStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {X : Additive (lieKernel G k)}, HasEllipticSpectrum X →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G),
    IsMaximalSplitTorus i → ∀ ν, IsGenericCocharacter i ν →
    ∀ J : Set (characterLattice T), J ⊂ simpleRelativeRoots i ν →
      X.toMul.val ∉ (standardParabolic i ν J).carrier _

end Langlands.Endoscopy.LieGlobal
