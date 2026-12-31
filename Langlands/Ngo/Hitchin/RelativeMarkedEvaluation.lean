import Langlands.Ngo.Hitchin.RigidifiedEvaluation
import Langlands.Ngo.Hitchin.TorusEvaluation

/-! # Uniqueness of centralizer sections over a family with a regular mark -/

universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Langlands.Ngo.Hitchin

/-- Evaluation at a regular mark detects sections after every change of parameter.
The second conclusion allows a subgroup such as the relative identity component. -/
def RelativeMarkedEvaluationStatement : Prop :=
  ∀ {k : Type u} [Field k] {X : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    {A : Over (Spec (.of k))} {T C P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C}
    [IsFinite π.left] [Flat π.left] [Surjective π.left] [Etale (π.left ∣_ rs)]
    [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
    {J : CommGroupScheme C.left} [IsAffineHom J.X.hom] [Flat J.X.hom]
    [LocallyOfFinitePresentation J.X.hom] {M : Type u} [AddCommGroup M]
    {a : Parameter X C A} (e : TorusEvaluation X π P J M a) {H : RegularTorusChart rs π P J M},
    e.Extends H → ∀ x : A ⟶ X, regularAt X rs a x = ⊤ →
    (∀ R : Over A.left, Function.Injective (markedEvaluation X J a x R)) ∧
    ∀ (J' : CommGroupScheme C.left) (i : J'.X ⟶ J.X) [Mono i] (R : Over A.left),
      Function.Injective (markedEvaluation X J' a x R)

end Langlands.Ngo.Hitchin
