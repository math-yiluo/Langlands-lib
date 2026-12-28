import Langlands.Endoscopy.Classification.LateFinite

/-! # The global determinant and the discriminants in the local tables -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket Parameter Parameter.LocalKind Parameter.GlobalGL

universe u v w i g r o e
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

/-- The determinant on the Weil group in the ordinary standard representation.
The unitary branch is unused. -/
def Index.weilDiscriminant : (G : Index (Quadratic W)) → G.Weil →* ℂˣ
  | .evenO _ (some η) _ => η.val
  | .oddSO _ | .sp _ | .evenO _ none _ | .unitary _ _ => 1

namespace PacketTable.SimpleLifts
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} {T : D.Places}

/-- Determinant of the supplementary sum, with the marked parent repeated. -/
def Central.added (C : D.Central) (j : (B.P x).I) : HeckeCharacter D.E :=
  C.omega j ^ (B.factorLength x j).val * C.determinant

variable (P : FiniteData T)

structure FiniteData.Discriminants : Prop where
  atU : ∀ y, P.center.determinant.finiteComponent D.place (P.distinguished.ab y) =
    x.G.weilDiscriminant y
  atV : ∀ v y, P.center.determinant.finiteComponent (T.place v) ((P.auxiliary v).ab y) =
    (T.aux v).key.G.weilDiscriminant y
  square : ∀ j, P.center.added j ^ 2 = 1
  addedU : ∀ j y, (P.center.added j).finiteComponent D.place (P.distinguished.ab y) =
    Matrix.GeneralLinearGroup.det (aWeil (blockRep (B.factorLength x j) (D.rep j)).val y) *
      x.G.weilDiscriminant y
  addedV : ∀ j v y, (P.center.added j).finiteComponent (T.place v) ((P.auxiliary v).ab y) =
    Matrix.GeneralLinearGroup.det (aWeil
      (blockRep (B.factorLength x j) ((P.auxiliary v).rep j)).val y) *
      (T.aux v).key.G.weilDiscriminant y

end PacketTable.SimpleLifts

def LateDeterminantStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} {T : D.Places},
    PacketTable.SimpleLifts.Assembly T → x.G.kind ≠ .unitary →
      ∀ P : PacketTable.SimpleLifts.FiniteData T, P.Tests → P.Discriminants

end Langlands.Endoscopy.Classification
