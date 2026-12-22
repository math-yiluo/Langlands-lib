import Langlands.Endoscopy.CoTempered.MixedBranch
import Langlands.Endoscopy.CoTempered.MixedAuxiliary
import Langlands.Endoscopy.CoTempered.StarRefined

/-! # Lifting a mixed presentation to the scalar diagram in case (4c) -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedEndpoint
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open ECR.NegativePacking MixedStandard MainDiagram
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁
namespace MixedLift

/-- Statements for the parameter, the good-type comparison and the refined diagram. -/
structure Lemmas : Prop where
  inducing : MixedInducingStatement.{u,g,max g r,i,o,w,t,v,k,a,l}
  models : MixedModelsStatement.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
  cancel : SimConjCancelStatement.{u,0}
  tensor : InitialTensorStatement.{u,u,w}
  independent : LocalIndependenceStatement.{t,v,k,i,g,max g r,o}
  ambient : JacquetAmbientStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h}
  split : MixedMarkedSplitStatement.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul}
  hatted : MixedHattedStatement.{u,g,max g r,i,o,w,t,v,k}
  block : MixedBlockShapeStatement.{u}
  operators : MixedOperatorsGLStatement.{u,uc,ul}
  one : OneBlockStatement.{t,v,k,i,g,max g r,o,a}
  residual : ResidualDualityStatement.{u,g,max g r,i,o,t,v,k}
  regular : DiagramRegularityStatement.{g,max g r}

variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c} {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)) (N : P.p.Counts)
    {H : P.q.Counts} {z : Key K} {h' : (L.table K).Presentation z} {Z : h'.Counts}
    (D : StarMixedModels (L.ops K) P.p N P.q H h' Z (MixedShift.replacement c.X C dual hρ hg).blocks)
    (I : MixedSelect.Input.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
        P.p.residual P.q.residual h'.residual D.d)
    (b : Λ) (ρ : ∀ j, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim j))

set_option maxHeartbeats 1600000 in
/-- Product coordinates for a specified induction family on the original group. -/
def Product (A : MixedSelect.Selected I) (U : Family.{g,max g r} c.X.D.inducing.group) : Prop :=
    Nonempty (JacquetProduct.{g,max g r,i,o,u,f,_,max g r} I.run.N c.inducingClass
      ⟨((L.table K).P P.p.residual).group,((L.table K).packet P.p.residual).label A.occ⟩
      C.d (C.m-1) (steps C) c.X.D.inducing (StarMember.ofKey (L.table K) P.p.residual A.occ)
      (U 0 (word (count C) (steps C+1))))

set_option maxHeartbeats 4500000 in
/-- The selected negative ordered induction is realized in the same tower as the Jacquet calculation. -/
def Orders : Prop :=
  ∀ A : MixedSelect.Selected I, ∃ O : MixedSource.Order.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} A b ρ,
    Product.{u,g,r,i,o,w,t,v,k,a,l,h,f} P N D I A
      (@MixedSource.Order.D.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} V _ _ K (L.table K)
        (L.transfer K) Λ S (L.ops K) W _ ok c C dual hρ hg P.p.residual P.q.residual
        h'.residual D.d I A b ρ O)

set_option maxHeartbeats 2600000 in
/-- Realizations needed only at compatible selected data. The refined model applies
in both types. The marked comparison is used only in good type. -/
def Realizations : Prop :=
  ∀ (A : MixedSelect.Selected I)
    (M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N A.occ)
    (s : N.Summand (((L.table K).packet P.p.residual).label A.occ))
    (X : StarData.{u,g,max g r,i,o}) (T : StarKeyData X (L.table K) P.p)
    (mark : StarMarked (L.ops K) S T N ⟨A.occ,s⟩) (paired : X.I.act.IntertwiningMap X.I.act)
    (E : MixedGamma.Expansion c.X C X),
    M.b = b → MixedProducts.First.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f} A M →
    X.factors = M.factors → mark.hnt.m₀ = M.m →
    HEq paired ((L.ops K).blockOp P.p T.one T.j P.p.flipAll
      (((L.table K).packet P.p.residual).toSupport A.occ)).selfMap →
    X.residual = c.X.D.residual → HEq X.eτ c.X.D.eτ →
    mark.ordinary.key = c.mark.ordinary.key → HEq mark.ordinary.occ c.mark.ordinary.occ →
    mark.ρ = c.mark.ρ →
    SimConj (fun t => (E.A.val t).val) (arthurBlock (ρ C.ρ) (C.d - 1).toPNat' 2) →
    StarRefinedAt.{u,g,r,i,o,t,v,k,a,l,b₁,e₁,j₂,m₁,s₁} L T mark.hnt paired ∧
    (∀ F : StarMixedFacts (L.ops K) P.x,
      (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j) →
      ((c.X.block ≠ C.ρ ∨ c.X.D.b < C.d) →
        MixedProducts.Second.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f,j₁,z₂} A M X
          (N.matchOcc ⟨A.occ,s⟩)) ∧
      ∃ U : MixedPairing.Comparison (L.transfer K) P.y P.x,
        Nonempty (MixedBranch.Factors.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul}
          (p := P.p) (hρ := hρ) (hg := hg) E U) ∧
        Nonempty (MixedBranch.Table.{u,g,max g r,i,o,w,t,v,k,a,l,h,f}
          (D.action mark.realizes F) I U ⟨A.occ,s⟩))

end MixedLift
open MixedLift

set_option maxHeartbeats 3000000 in
/-- Construct a lift for the mixed scalar step, using the smaller packet input
and the two product models. Only the selected inducing class needs a singleton fiber. -/
def MixedLiftStatement : Prop :=
  Lemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,uc,ul} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀), C.CaseC → L.PacketInput c.key.G →
    StandardRange (L.table K) → BlockTraceCatalog (L.table K) →
    ∀ {names : MixedKeys.Names c} {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
      (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)) (N : P.p.Counts),
    (∀ z ∈ c.X.φ₀, dual z.1 = z.1) →
    (L.ops K).Realizes P.p N → ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b →
    ∀ (b : Λ), (S.deg b).val = c.X.dim C.ρ →
    ∀ (ρ : ∀ j, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim j))
      (H : JacquetBasisA c C b), H.m = c.X.dim → HEq H.ρ ρ →
    (∀ j w, Matrix.trace ((ρ (c.blocks.label j)).val (w, 1)).val =
      Matrix.trace ((c.blocks.block j).φ.val (w, 1)).val) →
    (∀ b, (∃ n, (b, n) ∈ c.X.φ₀) → ∀ (l m : ℕ+) w (d a : SL₂),
      Matrix.trace (((L.table K).block P.p.residual.G P.p.residual.field_eq (names.block (b,l,m))).val
        ((w,d),a)).val = Matrix.trace (arthurBlock (ρ b) l m
          ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a))) →
    PacketCoordinates.Normalized (L.ops K) P.p →
    ∀ {H' : P.q.Counts} {z : Key K} {h' : (L.table K).Presentation z} {Z : h'.Counts}
      (D : StarMixedModels (L.ops K) P.p N P.q H' h' Z (MixedShift.replacement c.X C dual hρ hg).blocks)
      (I : MixedSelect.Input.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
        P.p.residual P.q.residual h'.residual D.d),
    (∀ e, 2 ≤ e → (C.ρ,e) ∉ TableOcc.param I.T.L I.swap.occ →
      I.T.jac C.ρ e (atom (TableOcc.code I.swap.occ)) = 0) →
    Orders.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N D I b ρ →
    Realizations.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} P N D I b ρ →
    Nonempty (StarLiftC.{u,g,r,i,o,w,t,v,k,a,l,max u ul,max o t,o,b₁,e₁,j₂,m₁,s₁} L c C)

#check MixedLiftStatement
end Langlands.Endoscopy.CoTempered
