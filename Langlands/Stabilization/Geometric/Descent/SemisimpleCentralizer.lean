import Langlands.GroupScheme.Absolute.SolvableSemisimpleCentralizer.PointRigidity
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatio

/-! # Reductivity of the connected centralizer and the simply connected case -/

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.IdentityComponent

/-- The connected centralizer of a semisimple point is reductive. If the derived
subgroup of the ambient group is simply connected the full centralizer is already
connected reductive. -/
def SemisimpleCentralizerStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (x : rationalPoints G),
    SemisimplePoint.IsSemisimple x →
      IsConnectedReductive (identityComponent (fullCentralizer hG x).group) ∧
      (HasSimplyConnectedDerivedGroup G → IsConnectedReductive (fullCentralizer hG x).group)

/-- Transfer the first assertion to the preimage used for descent, using the
subgroup identity in the rational component comparison. -/
theorem CentralQuotient.descendant_reductive_of_lift
    (hss : SemisimpleCentralizerStatement.{u}) (hcomp : RationalComponentRatioStatement.{u})
    {F : Type u} [Field F] [CharZero F] {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {G Q : GroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}
    (h : CentralQuotient i q) {x : rationalPoints G} (hx : SemisimplePoint.IsSemisimple x) :
    IsConnectedReductive (descendant h.target (rationalPoints.map q x) q) := by
  let A := SubgroupFunctor.range (neutralι h.source x)
  have hn : A.IsRepresentedBy (neutralι h.source x) :=
    ⟨(neutralι_closed h.source x).mono_overHom, rfl⟩
  have hd : A.IsRepresentedBy (descendantι h.target (rationalPoints.map q x) q) :=
    ⟨(descendantι_closed _ _ _).mono_overHom, (hcomp F Z G Q i q h x).1.symm⟩
  exact IsConnectedReductive.of_iso (hd.isoOfIsRepresentedBy hn) (hss F G h.source x hx).1

end Langlands.Stabilization.Geometric.Descent
