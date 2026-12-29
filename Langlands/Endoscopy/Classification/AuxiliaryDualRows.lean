import Langlands.Endoscopy.Classification.AuxiliaryPairings
import Langlands.Endoscopy.Classification.LatePositive

/-! # Transporting determinant actions to the auxiliary dual packets -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u v w i g r o a e l

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- A representative of the corresponding source class with unchanged determinant. -/
def Swap.PreservesDet (d : B.Swap x) : Prop :=
  ∀ s, ∃ t, d.quotient ((B.P x).family.centralRelations.mkQ s) =
    (B.P d.original).family.centralRelations.mkQ t ∧
    (B.P d.original).family.det t = (B.P x).family.det s

/-- Duality need only commute with determinant twisting on the source packet. -/
def Swap.DualTwist (d : B.Swap x) (J : B.Duality) : Prop :=
  ∀ (χ : (B.group x).X →* ℂˣ) (δ : B.S.DetTwist (B.P x).group),
    (∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1) →
    (∀ c : (B.group x).Irr.{g,r}, Nonempty (((B.group x).model (δ.twist c)).representation.Equiv
      (twist χ ((B.group x).model c).representation))) →
    ∀ j, J.dual _ (δ.twist (d.old.label j)) = δ.twist (J.dual _ (d.old.label j))

/-- Input on the tempered occurrences and the operations used in dualization. -/
structure Swap.SourceAction (d : B.Swap x) (J : B.Duality) : Prop where
  free : (B.packet d.original).MultiplicityFree
  even : B.EvenAction d.original
  compatible : B.C.kind (B.P x).group = .evenO → d.PreservesDet ∧ d.DualTwist J

namespace SimpleLifts.Places
variable {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} (T : D.Places)

def SourceActions (R : T.Rows.{u,v,w,i,g,r,o,e,l}) : Prop :=
  ∀ v, (R v).row.swap.SourceAction (R v).U.J

end SimpleLifts.Places
end PacketTable

/-- Transport through dualization and the actual assignment, then assemble
with the subsets defined by the Aubert sign identity. -/
def AuxiliaryDualRowsStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {P : InfinitesimalData.{u,v,w,l} B.C}
    (X : B.AubertRow P x) (J : B.Duality), X.Assigned J → X.swap.SourceAction J →
      (B.packet x).MultiplicityFree ∧ B.EvenAction x) ∧
  (LatePositiveStatement.{u,v,w,i,g,r,o,e,l} → LateAssemblyStatement.{u,v,w,i,g,r,o,a,e} →
    ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
      (G : Index (Quadratic W)) (ψ : G.Param), L.GlobalCase G ψ →
      ∀ (D : (L.table G.extension).SimpleLifts.{u,v,w,i,g,r,o,e} (G.key ψ))
        (T : D.Places) (R : T.Rows.{u,v,w,i,g,r,o,e,l}), T.SourceActions R →
        ∃ A : PacketTable.SimpleLifts.Assembly (T.withSigns R), A.globalization.Rows)

end Langlands.Endoscopy.Classification
