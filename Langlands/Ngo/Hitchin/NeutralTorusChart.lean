import Langlands.Ngo.Hitchin.PointedPicardExtension

/-!
# Regular torus chart of the neutral centralizer

In the comparison of the two Picard models of Ngô §5.5, the torus
trivialized at the regular mark is the same for both groups.
-/

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

universe u v

namespace Langlands.Ngo.Hitchin

/-- Over the regular open every section belongs to the relative identity
component. A torus chart for the full group therefore induces a unique
compatible chart for the neutral group, for the same choices of frames. -/
def NeutralTorusChartStatement : Prop :=
  ∀ (B : Scheme.{u}) (X : Over B) (C : Over X.left) (rs : C.left.Opens)
    (J J' : CommGroupScheme C.left) [Smooth J.X.hom]
    [GeometricallyConnected (J.X.hom ∣_ rs)] (i : J' ⟶ J),
    IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom i) →
    (∀ V : Over C.left, Set.range V.hom ⊆ rs →
      Function.Bijective (fun g : V ⟶ J'.X => g ≫ (CommGroupScheme.groupHom i).hom.hom)) ∧
    ∀ (T : Over X.left) (π : T ⟶ C) (P : Over X.left) (M : Type v) [AddCommGroup M]
      (H : RegularTorusChart rs π P J M),
      ∃! H' : RegularTorusChart rs π P J' M, CompatibleTorusCharts i H' H

end Langlands.Ngo.Hitchin
