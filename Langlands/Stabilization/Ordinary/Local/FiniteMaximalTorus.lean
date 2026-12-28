import Langlands.GroupScheme.InnerAutomorphism
import Langlands.GroupScheme.Torus.LatticeGalois
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.Global.Adelic

/-! # A rational maximal torus with prescribed conjugacy class at a finite place -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- A maximal torus of a connected reductive group over a finite completion
is conjugate there to the base change of a maximal torus over the number field. -/
def FiniteMaximalTorusStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (v : FinitePlace F)
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    let b := algebraBaseMap F (v.adicCompletion F)
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of (v.adicCompletion F))))
      (j : T.toGrp ⟶ (GroupScheme.baseChange b).obj G),
      IsMaximalTorus (T := T) j →
      ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G),
        IsMaximalTorus (T := S) i ∧
        ∃ (a : (GroupScheme.baseChange b).obj S.toGrp ≅ T.toGrp)
          (g : Over.mk (𝟙 _) ⟶ ((GroupScheme.baseChange b).obj G).X),
          (GroupScheme.baseChange b).map i ≫ (((GroupScheme.baseChange b).obj G).innerIso g).hom =
            a.hom ≫ j

end Langlands.Stabilization.Ordinary.Local
