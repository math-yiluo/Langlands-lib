import Langlands.Endoscopy.CoTempered.MixedComponentSelectFamily
import Langlands.Endoscopy.CoTempered.MixedModels
import Langlands.Endoscopy.CoTempered.MixedInducing
import Langlands.Endoscopy.CoTempered.JacquetChoiceA

/-! # A marked auxiliary member with the mixed factor expansion -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedEndpoint
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁

set_option maxHeartbeats 1800000 in
/-- Keep the selected standard data together with any additional condition
on the source, such as the coordinates of the ordered negative product. -/
def MixedComponentAuxiliary.FamilyOfSource : Prop :=
  MixedInducingStatement.{u,g,max g r,i,o,w,t,v,k,a,l} →
  MixedModelsStatement.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} →
  SimConjCancelStatement.{u,0} → StarShapeStatement.{u,g,max g r,i,o,w,t,v,k} →
  InitialTensorStatement.{u,u,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀), C.CaseC →
    ∀ {names : MixedKeys.Names c} {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
      (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)) (N : P.p.Counts),
    (∀ z ∈ c.X.φ₀, dual z.1 = z.1) →
    ∀ (b : Λ) (ρ : ∀ j, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim j))
      (H : JacquetBasisA c C b), H.m = c.X.dim → HEq H.ρ ρ →
    (∀ j w, Matrix.trace ((ρ (c.blocks.label j)).val (w, 1)).val =
      Matrix.trace ((c.blocks.block j).φ.val (w, 1)).val) →
    (∀ b, (∃ n, (b, n) ∈ c.X.φ₀) → ∀ (l m : ℕ+) w (d a : SL₂),
      Matrix.trace (((L.table K).block P.p.residual.G P.p.residual.field_eq (names.block (b,l,m))).val
        ((w,d),a)).val = Matrix.trace (arthurBlock (ρ b) l m
          ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a))) →
    ∀ {z d : Key K} (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
        P.p.residual P.q.residual z d)
    (Q : ∀ (A : MixedComponentSelect.FamilySelected I),
      MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N A.occ → Prop),
    (∀ (ψ : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) P.p.residual.G.degree),
    (∃ ψ₀, aClassOf ψ₀ = P.p.residual.ψ.val ∧ ∀ w d a,
      Matrix.trace (ψ₀.val ((w,d),a)).val = Matrix.trace
        (ψ.val ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a)).val) →
    ∃ (A : MixedComponentSelect.FamilySelected I) (J : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
      c C P.p N A.occ), J.dim = c.X.dim ∧ HEq J.ρ ρ ∧ J.ψ = ψ ∧ Q A J) →
    ∃ (A : MixedComponentSelect.FamilySelected I)
      (J : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N A.occ)
      (s : N.Summand (((L.table K).packet P.p.residual).label A.occ))
      (X : StarData.{u,g,max g r,i,o}) (T : StarKeyData X (L.table K) P.p)
      (mark : StarMarked (L.ops K) S T N ⟨A.occ,s⟩) (paired : X.I.act.IntertwiningMap X.I.act)
      (E : MixedGamma.Expansion c.X C X),
      Q A J ∧ X.factors = J.factors ∧ mark.hnt.m₀ = J.m ∧
      HEq paired ((L.ops K).blockOp P.p T.one T.j P.p.flipAll
        (((L.table K).packet P.p.residual).toSupport A.occ)).selfMap ∧
      X.residual = c.X.D.residual ∧ HEq X.eτ c.X.D.eτ ∧
      mark.ordinary.key = c.mark.ordinary.key ∧ HEq mark.ordinary.occ c.mark.ordinary.occ ∧
      mark.ρ = c.mark.ρ ∧
      SimConj (fun t => (E.A.val t).val) (arthurBlock (ρ C.ρ) (C.d - 1).toPNat' 2) ∧
      ∀ M : StarMaps X, M.paired = paired → StarAt (L.ops K) P.p N ⟨A.occ,s⟩ T M

#check MixedComponentAuxiliary.FamilyOfSource
end Langlands.Endoscopy.CoTempered
