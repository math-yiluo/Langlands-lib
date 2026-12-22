import Langlands.GroupScheme.Derived.Basic
import Langlands.GroupScheme.LocalGroupIso
import Langlands.GroupScheme.Torus.Maximal
import Langlands.GroupScheme.Reductive.Basic

/-! # The derived group and a geometric maximal torus on arbitrary tests -/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular

open GroupScheme

universe u

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A geometric isomorphism respects derived groups on every test over the
algebraic closure. The transported maximal torus and the derived group
generate all test points in one product. -/
def GeometricProductStatement : Prop :=
  ∀ (k : Type u) [Field k] (J G P D : GroupScheme (Spec (CommRingCat.of k)))
    (p : P ⟶ J) (d : D ⟶ G),
    IsConnectedReductive J → IsConnectedReductive G →
    IsDerivedSubgroup p → IsDerivedSubgroup d →
    ∀ (e : LocalGroupIso J G ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (AlgebraicClosure k)))))
      (V : Over (Spec (CommRingCat.of k)))
      (a : V ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (AlgebraicClosure k)))),
      (∀ x : V ⟶ P.X, ∃ h : V ⟶ D.X, h ≫ d.hom.hom = e.toFun a (x ≫ p.hom.hom)) ∧
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of k))) (j : T.toGrp ⟶ J),
        IsMaximalTorus j → ∀ g : V ⟶ G.X, ∃ (t : V ⟶ T.X) (h : V ⟶ D.X),
          g = e.toFun a (t ≫ j.hom.hom) * (h ≫ d.hom.hom)

end Langlands.Stabilization.Singular
