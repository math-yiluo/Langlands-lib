import Langlands.Ngo.Hitchin.FamilyComponents

/-! # Equality of geometric component classes in a smooth family atlas -/

universe u
open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

/-- The component agreement of two global families is detected by a single open
when the presheaf has a smooth chart with smooth surjective overlap covers. -/
def SmoothAtlasComponentsStatement : Prop :=
  ∀ {B : Scheme.{u}} {F : Presheaf B} (A : FamilyAtlas F) [Smooth A.chart.hom]
    (ξ η : F.obj (op (Over.mk (𝟙 B)))),
    ∃ W : B.Opens, ∀ {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ B),
      let t : Over.mk b ⟶ Over.mk (𝟙 B) := Over.homMk b (Category.comp_id _)
      familyClass F b (F.map t.op ξ) = familyClass F b (F.map t.op η) ↔
        b (IsLocalRing.closedPoint Ω) ∈ W

end Langlands.Ngo.Hitchin
