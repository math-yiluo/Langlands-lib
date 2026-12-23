import Langlands.Endoscopy.CoTempered.MixedPlaneOrder
import Langlands.Endoscopy.CoTempered.MixedPlaneTempered
import Langlands.Endoscopy.CoTempered.MixedPlaneRestriction

/-! # Applying the restricted Jacquet table at the empty endpoint -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedScalar MixedReplacement
open MixedSelectionTable MainDiagram
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ f₂ s₂
set_option maxHeartbeats 6000000

variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {A : Coordinates L c C}
    {P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)}
    {j : Fin P.q.t} (D : InnerKeys P.q j) {N : P.p.Counts} {H : P.q.Counts}
    (Z : MixedPlane (L.ops K) P.p N P.q H D.base D.z (MixedShift.replacement c.X C id rfl rfl).blocks)
    (I : MixedSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C id rfl rfl
      P.p.residual P.q.residual D.base Z.d)
    (U : c.blocks.WeilFamily)

/-- Analytic model and second product at the chosen occurrence. The comparison
is fixed before choosing a realization of the marked summand. -/
def AtOrder (O : SelectedOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N Z I U)
    (T : MixedPairing.Comparison (L.transfer K) P.y P.x) : Prop :=
  ∀ Y : Auxiliary.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N Z I A.b U, Y.sel = O.sel →
    StarRefinedAt.{u,g,r,i,o,t,v,k,a,l,b₁,e₁,j₂,m₁,s₁} L Y.data.T Y.data.mark.hnt Y.data.paired ∧
    MixedProducts.FamilySecond.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f,j₁,z₂}
      Y.sel Y.M Y.data.X (N.matchOcc ⟨Y.sel.occ,Y.data.j⟩) ∧
    Nonempty (MixedBranch.Factors.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul}
      (p := P.p) (hρ := (rfl : id C.ρ = C.ρ)) (hg := (rfl : id c.X.block = c.X.block)) Y.data.E T)

/-- Data for one order over one fixed family table. -/
structure Application where
  existence : ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b
  order : SelectedOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N Z I U
  outside : JacquetOccurrence.Outside I.T C.ρ I.swap.occ
  T : MixedPairing.Comparison (L.transfer K) P.y P.x
  table : TableModel D Z I T
  atOrder : AtOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} D Z I U order T

variable {D Z I U}

theorem Application.member
    (B : Application.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} D Z I U)
    (E : Conditions P D) (hd : C.d = 2)
    (empty : natBlocks (MixedShift.replacement c.X C id rfl rfl).blocks.base = 0)
    (Y : Auxiliary.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N Z I A.b U) :
    Nonempty (AtMember.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} D Y) := by
  obtain ⟨refined,second,⟨factors⟩⟩ := B.atOrder Y (uniqueSelection Z.single Y.sel B.order.sel)
  exact ⟨⟨(E.temperedPair hd empty).diagram E.norm Y refined,B.T,B.table,second,factors⟩⟩

/-- The first product generates the source. Uniqueness places every
prepared member at the same selection for the second product. -/
theorem Conditions.rows_of_application (E : Conditions P D)
    (hd : C.d = 2) (empty : natBlocks (MixedShift.replacement c.X C id rfl rfl).blocks.base = 0)
    (cat : BlockTraceCatalog (L.table K)) (weight : D.Weight)
    (models : ∀ (N : P.p.Counts) (H : P.q.Counts), (L.ops K).Realizes P.p N →
      ∀ real : (L.ops K).Realizes P.q H,
      ∃ (R : Row.{u,g,max g r,i,o,w,t,v,k,a,l,h} P D N H) (U : c.blocks.WeilFamily),
        R.weight = weight ∧ Nonempty (Application.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
          D (E.models R real) R.I U)) :
    E.Rows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} weight := by
  intro N H hn hh
  obtain ⟨R,U,hw,⟨B⟩⟩ := models N H hn hh
  exact ⟨R,A.b,U,hw,⟨B.order.source E.range cat hn B.existence B.outside⟩,B.member E hd empty⟩

variable {F : Type f₂} [Field F] [TopologicalSpace F] {T : JacquetTable (L.table K) W}
    {G : Index (Quadratic V)} {J : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {Q : Diagrams.{u,g,max g r,i,o,w,t,v,k,a,l,h} T G c C id rfl rfl
      P.p.residual P.q.residual D.base Z.d J}
    {cmp : MixedPairing.Comparison (L.transfer K) P.y P.x}
    {H' : TableJacquetData (L.table K) F W} {Ω : MixedTail.Scope T.spectrum}

/-- A selection result supplies both the missing-block vanishing and the
operator on the plane. Only the bottom segment of the extension is used. -/
def Application.ofResult (X : ExtensionData D Z Q cmp H' Ω)
    (selection : MixedSelectionTableStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f₂,s₂})
    (bounded : MixedBoundedStatement.{t,v,k,i,g,max g r,o,w,f₂,s₂})
    (projection : MixedProjectionStatement.{t,v,k,i,g,max g r,o,w,f₂})
    (system : MixedSelectionTable.System.{g,max g r,i,o,w,t,v,k,f₂,s₂} T H' Ω G)
    (hd : C.d = 2) (ht : C.t = 2) (result : Result Ω Q)
    (existence : ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b)
    (O : SelectedOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N Z result.input U)
    (atOrder : AtOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
      D Z result.input U O cmp) :
    Application.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} D Z result.input U :=
  ⟨existence,O,result.outside _,cmp,X.table selection bounded projection system (ht.trans hd.symm) result,
    atOrder⟩

end Langlands.Endoscopy.CoTempered.MixedPlane
