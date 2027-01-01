import Langlands.Stabilization.Ordinary.Local.TorusLeviPresentation
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # The actual marked Levi chain after extending a local field -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

/-- Extend a chain from the marked torus to the ambient group and identify
either endpoint by a given isomorphism. Keep the maps of the base-changed
parabolic and Levi, and compare the two tests over a copy of the field. -/
def TorusLeviExtensionStatement : Prop :=
  ∀ (V W : Type) [Field V] [Field W] [Algebra V W]
    (G P M : GroupScheme (Spec (CommRingCat.of V))) (T : CommGroupScheme (Spec (CommRingCat.of V)))
    (i : T.toGrp ⟶ G) (p : P ⟶ G) (m : M ⟶ P) (t : T.toGrp ⟶ M),
    IsConnectedReductive G → IsMaximalTorus i → IsParabolicSubgroup p →
    IsRationalLeviSubgroup m → t ≫ m ≫ p = i →
    let B := GroupScheme.baseChange (algebraBaseMap V W)
    ∀ (H : GroupScheme (Spec (CommRingCat.of W))) (S : CommGroupScheme (Spec (CommRingCat.of W)))
      (f : B.obj G ≅ H) (a : S.toGrp ≅ B.obj T.toGrp),
      let r := B.map p ≫ f.hom
      let n := B.map m
      let s := a.hom ≫ B.map t
      IsParabolicSubgroup r ∧ IsRationalLeviSubgroup n ∧ IsMaximalTorus s ∧
      s ≫ n ≫ r = a.hom ≫ B.map i ≫ f.hom ∧
      (¬ IsIso (m ≫ p) ↔ ¬ IsIso (n ≫ r)) ∧
      (Function.Bijective (algebraMap V W) →
        ((∀ χ : (Gm (Spec (CommRingCat.of V))).toGrp ⟶ T.toGrp, IsCentral (χ ≫ t)) ↔
          ∀ ψ : (Gm (Spec (CommRingCat.of W))).toGrp ⟶ S.toGrp, IsCentral (ψ ≫ s)))

end Langlands.Stabilization.Ordinary.Local
