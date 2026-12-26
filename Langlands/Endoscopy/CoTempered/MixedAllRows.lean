import Langlands.Endoscopy.CoTempered.MixedAllBranch
import Langlands.Endoscopy.CoTempered.MixedComponentLiftFamily
import Langlands.Endoscopy.CoTempered.MixedPlaneComponentStep

/-! # One mixed comparison for the selected rows of case (c) -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedAllRows
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open MixedComponentSelectionTable MainDiagram MixedScalar SmoothRep MixedRealization MixedPlane
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ n f₂ s₂
set_option maxHeartbeats 5500000

section
variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c} {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg))

/-- One expansion for the comparison and an extra property that follows from
its component map and duality. The expansion used to construct the comparison
may differ from any expansion used subsequently. -/
def Source (Jd : (L.table K).Duality)
    (Q : MixedPairing.Comparison (L.transfer K) P.y P.x → Prop) : Prop :=
  ∃ (X : StarData.{u,g,max g r,i,o}) (E : MixedGamma.Expansion c.X C X)
    (move : A ((L.table K).P P.y).I ≃+ A ((L.table K).P P.x).I),
    Nonempty (MixedAllBranch.Inputs.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul,n}
      (J := L.transfer K) (y := P.y) (p := P.p) (hρ := hρ) (hg := hg) E Jd move) ∧
    ∀ U : MixedPairing.Comparison (L.transfer K) P.y P.x, U.move = move →
      (∀ π, HEq (U.dual π) (Jd.dual _ π)) → Q U

variable (N : P.p.Counts)
    {H : P.q.Counts} {z : Key K} {h' : (L.table K).Presentation z} {Z : h'.Counts}
    (D : StarMixedModels (L.ops K) P.p N P.q H h' Z (MixedShift.replacement c.X C dual hρ hg).blocks)
    (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
        P.p.residual P.q.residual h'.residual D.d)
    (b : Λ) (ρ : ∀ j, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim j))

/-- The refined model, second product and a source for the family table.
The second product keeps its original range of application. -/
def OrdinaryRows : Prop :=
  ∀ (A : MixedComponentSelect.FamilySelected I)
    (M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N A.occ)
    (s : N.Summand (((L.table K).packet P.p.residual).label A.occ))
    (X : StarData.{u,g,max g r,i,o}) (T : StarKeyData X (L.table K) P.p)
    (mark : StarMarked (L.ops K) S T N ⟨A.occ,s⟩) (paired : X.I.act.IntertwiningMap X.I.act)
    (E : MixedGamma.Expansion c.X C X),
    M.b = b → MixedComponentProducts.FamilyFirst.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f} A M →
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
        MixedComponentProducts.FamilySecond.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f,j₁,z₂} A M X
          (N.matchOcc ⟨A.occ,s⟩)) ∧
      Source.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} P I.swap.dual (fun U =>
        Nonempty (MixedComponentBranch.FamilyTable.{u,g,max g r,i,o,w,t,v,k,a,l,h,f}
          (D.action mark.realizes F) I U ⟨A.occ,s⟩)))

end

section
variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {A : Coordinates L c C}
    {P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)}
    {j : Fin P.q.t} (D : InnerKeys P.q j) {N : P.p.Counts} {H : P.q.Counts}
    (Z : MixedPlane (L.ops K) P.p N P.q H D.base D.z (MixedShift.replacement c.X C id rfl rfl).blocks)
    (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C id rfl rfl
      P.p.residual P.q.residual D.base Z.d)
    (U : c.blocks.WeilFamily)

/-- The two assertions independent of the ambient comparison at each
preparation of the same order. -/
def PlaneRows (O : ComponentOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P I U) : Prop :=
  ∀ Y : ComponentOrder.Prepared N O,
    StarRefinedAt.{u,g,r,i,o,t,v,k,a,l,b₁,e₁,j₂,m₁,s₁} L Y.data.T Y.data.mark.hnt Y.data.paired ∧
    MixedComponentProducts.FamilySecond.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f,j₁,z₂}
      O.sel Y.M Y.data.X (N.matchOcc ⟨O.sel.occ,Y.data.j⟩)

end

/-- Both uses of the local scalar inputs in the mixed packet step. -/
structure Applications : Prop where
  ordinary : ∀ {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c} {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)) (N : P.p.Counts)
    {H : P.q.Counts} {z : Key K} {h' : (L.table K).Presentation z} {Z : h'.Counts}
    (D : StarMixedModels (L.ops K) P.p N P.q H h' Z (MixedShift.replacement c.X C dual hρ hg).blocks)
    (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
        P.p.residual P.q.residual h'.residual D.d)
    (b : Λ) (ρ : ∀ j, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim j)),
    OrdinaryRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n} P N D I b ρ →
    MixedComponentLift.FamilyRealizations.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
      P N D I b ρ
  plane : ∀ {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {A : Coordinates L c C}
    {P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)}
    {j : Fin P.q.t} (D : InnerKeys P.q j) {N : P.p.Counts} {H : P.q.Counts}
    (Z : MixedPlane (L.ops K) P.p N P.q H D.base D.z (MixedShift.replacement c.X C id rfl rfl).blocks)
    (U : c.blocks.WeilFamily)
    {F : Type f₂} [Field F] [TopologicalSpace F] {T : JacquetTable (L.table K) W}
    {G : Index (Quadratic V)} {J : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {Q : Diagrams.{u,g,max g r,i,o,w,t,v,k,a,l,h} T G c C id rfl rfl
      P.p.residual P.q.residual D.base Z.d J}
    {H' : TableJacquetData (L.table K) F W} {Ω : MixedTail.Scope T.spectrum}
    (_selection : MixedComponentSelectionTableStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f₂,s₂})
    (_bounded : MixedBoundedStatement.{t,v,k,i,g,max g r,o,w,f₂,s₂})
    (_projection : MixedProjectionStatement.{t,v,k,i,g,max g r,o,w,f₂})
    (_system : MixedComponentSelectionTable.System.{g,max g r,i,o,w,t,v,k,f₂,s₂} T H' Ω G)
    (_hd : C.d = 2) (_ht : C.t = 2) (result : Result Ω Q)
    (_existence : ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b)
    (O : ComponentOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P result.input U),
    Source.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} P Q.swap.dual
      (fun cmp => Nonempty (ComponentExtension D Z Q cmp H' Ω)) →
    PlaneRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,b₁,e₁,j₂,m₁,s₁} D Z result.input U O →
    Nonempty (ComponentApplication.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
      D Z result.input U)

/-- The uniform comparison supplies the ordinary realizations and the
application at a plane order. -/
def AllRowsStatement : Prop :=
  MixedAllBranch.AllBranchStatement.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul,n} →
  MixedAllBranch.Lemmas.{u,g,max g r,i,o,t,v,k,a,ul,n} →
  Applications.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,f₂,s₂}

end Langlands.Endoscopy.CoTempered.MixedAllRows
