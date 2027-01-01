import Langlands.Stabilization.TwistedElliptic.GeometricQuotientLift

/-! # Geometric adelic lifting from an adelically soluble source -/

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.AlgebraicGeometry.PointTopology
open scoped TensorProduct

namespace Langlands.Stabilization.Singular

universe u

/-- An adelic point of the source suffices for surjectivity on geometric
adelic points under the stated smoothness and connectedness hypotheses. -/
def GeometricAdelicSurjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {X Y : Over (Spec (CommRingCat.of F))}
    [IsAffineHom X.hom] [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (f : X ⟶ Y) [Smooth f.left] [Surjective f.left] [GeometricallyConnected f.left],
    Nonempty (RingPoint F X (Adeles F)) →
    ∀ d : RingPoint F Y (AlgebraicClosure F ⊗[F] Adeles F),
      ∃ x : RingPoint F X (AlgebraicClosure F ⊗[F] Adeles F), x ≫ f = d

end Langlands.Stabilization.Singular
