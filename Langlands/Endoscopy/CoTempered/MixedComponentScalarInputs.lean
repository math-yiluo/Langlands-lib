import Langlands.Endoscopy.CoTempered.MixedComponentScalarFamily
import Langlands.Endoscopy.CoTempered.MixedBranchRows

/-! # The scalar inputs of the mixed realizations in a fixed family -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedEndpoint
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open ECR.NegativePacking MixedStandard MainDiagram
open MixedKeyRows
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ n

namespace MixedComponentScalarInputs

section Hatted
variable
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {X : StarData.{u,g,r,i,o}} {E : MixedGamma.Expansion c.X C X}
    {nn : ℕ} {d : Fin nn → ℕ}

/-- A family with the total character of one hatted family has the total character of
every hatted family. -/
theorem sameTrace_hatted (hH : HattedTraceStatement.{u,t,v,k,i,g,r,o,w})
    (Z : ∀ j, ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (d j))
    (Y₀ : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl))
    (h₀ : MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y₀) (hZ : SameTrace Z Y₀.X) :
    ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y → SameTrace Z Y.X :=
  fun Y hY w b' c' => (hZ w b' c').trans (hH c.X C c.blocks dual hρ hg Y₀ Y h₀ hY w b' c')

/-- A family with the total character of one hatted family without its last member has
the total character of every hatted family without its last member. The last member of a
hatted family is `swapRep c.X.D.factors.gl`. -/
theorem sameTrace_hatted_castSucc (hH : HattedTraceStatement.{u,t,v,k,i,g,r,o,w})
    (Z : ∀ j, ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (d j))
    (Y₀ : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl))
    (h₀ : MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y₀)
    (hZ : SameTrace Z (fun i : Fin Y₀.m => Y₀.X i.castSucc)) :
    ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
      SameTrace Z (fun i : Fin Y.m => Y.X i.castSucc) :=
  fun Y hY w b' c' => (hZ w b' c').trans
    (SameTrace.castSucc (hH c.X C c.blocks dual hρ hg Y₀ Y h₀ hY)
      (Y₀.glDim.trans Y.glDim.symm) (Y₀.gl.trans Y.gl.symm) w b' c')

end Hatted

variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c} {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg))

/-- The scalar inputs at an expansion `E`: inputs `MixedBranchRows.AmbientInputs` of the
ambient comparison of the pair `(P.y, P.x)` at `E`, such that every comparison with their
identification of the endoscopic labels and their duality has the property `Q`. -/
def ScalarAt {X : StarData.{u,g,max g r,i,o}} (E : MixedGamma.Expansion c.X C X)
    (Q : MixedPairing.Comparison (L.transfer K) P.y P.x → Prop) : Prop :=
  ∃ I : MixedBranchRows.AmbientInputs.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul,n}
      (J := L.transfer K) (y := P.y) (p := P.p) (hρ := hρ) (hg := hg) E,
    ∀ U : MixedPairing.Comparison (L.transfer K) P.y P.x, U.move = I.move →
      (∀ π, HEq (U.dual π) (I.Jd.dual _ π)) → Q U

/-- The scalar inputs give a comparison carrying the factor inputs `MixedBranch.Factors`
and having the property `Q`. -/
theorem ScalarAt.factors (h : MixedBranchRows.Lemmas.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul,n})
    {X : StarData.{u,g,max g r,i,o}} {E : MixedGamma.Expansion c.X C X}
    {Q : MixedPairing.Comparison (L.transfer K) P.y P.x → Prop}
    (hs : ScalarAt.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} P E Q) :
    ∃ U : MixedPairing.Comparison (L.transfer K) P.y P.x,
      Nonempty (MixedBranch.Factors.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul}
        (p := P.p) (hρ := hρ) (hg := hg) E U) ∧ Q U := by
  obtain ⟨I, hI⟩ := hs
  exact I.exists_factors_and h Q hI

variable (N : P.p.Counts) {H : P.q.Counts} {z : Key K} {h' : (L.table K).Presentation z}
    {Z : h'.Counts}
    (D : StarMixedModels (L.ops K) P.p N P.q H h' Z (MixedShift.replacement c.X C dual hρ hg).blocks)
    (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
        P.p.residual P.q.residual h'.residual D.d)
    (b : Λ) (ρ : ∀ j, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim j))

set_option maxHeartbeats 2600000 in
/-- `MixedComponentLift.FamilyRealizations` with the comparison and its factor inputs
replaced by the scalar inputs `ScalarAt`: at every compatible selected datum, the refined
model, in good type the second product, and ambient inputs whose comparisons all have a
family table. -/
def Realizations : Prop :=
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
      ScalarAt.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} P E (fun U =>
        Nonempty (MixedComponentBranch.FamilyTable.{u,g,max g r,i,o,w,t,v,k,a,l,h,f}
          (D.action mark.realizes F) I U ⟨A.occ,s⟩)))

set_option maxHeartbeats 2600000 in
/-- The scalar inputs give the realizations `MixedComponentLift.FamilyRealizations`. -/
theorem familyRealizations (hL : MixedBranchRows.Lemmas.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul,n})
    (hR : Realizations.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n} P N D I b ρ) :
    MixedComponentLift.FamilyRealizations.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
      P N D I b ρ := by
  intro A M s X T mark paired E h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  obtain ⟨refined, good⟩ := hR A M s X T mark paired E h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  exact ⟨refined, fun F hF => ⟨(good F hF).1, (good F hF).2.factors P hL⟩⟩

variable (L c C) in
set_option maxHeartbeats 3600000 in
/-- `MixedComponentScalar.FamilyModels` with the realizations replaced by `Realizations`. -/
def Models : Prop :=
  ∃ A : MixedScalar.Coordinates L c C,
    ∀ (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl))
      (N : P.p.Counts) (H : P.q.Counts), (L.ops K).Realizes P.p N →
      ∀ dual : (L.ops K).Realizes P.q H,
    ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b ∧
    PacketCoordinates.Normalized (L.ops K) P.p ∧
    ∃ (z : Key K) (p : (L.table K).Presentation z), z.G.degree ≤ P.x.G.degree ∧
    ∀ (Z : p.Counts) (inner : (L.ops K).Realizes p Z),
    ∃ R : MixedComponentScalar.FamilyRow.{u,g,r,i,o,w,t,v,k,a,l,h} P N H p Z,
    ∀ order td te,
      let D := R.models inner dual order td te
      MixedComponentLift.FamilyOrders.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N D R.I A.b
        (@MixedScalar.Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A) ∧
      Realizations.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n}
        P N D R.I A.b
        (@MixedScalar.Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A)

variable (L c C) in
set_option maxHeartbeats 3600000 in
/-- The scalar inputs give the models `MixedComponentScalar.FamilyModels`. -/
theorem familyModels (hL : MixedBranchRows.Lemmas.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul,n})
    (hM : Models.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n} L c C) :
    MixedComponentScalar.FamilyModels.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
      L c C := by
  obtain ⟨A, hA⟩ := hM
  refine ⟨A, fun P N H hN dual => ?_⟩
  obtain ⟨hex, hnorm, z, p, hz, hp⟩ := hA P N H hN dual
  refine ⟨hex, hnorm, z, p, hz, fun Z inner => ?_⟩
  obtain ⟨R, hR⟩ := hp Z inner
  refine ⟨R, fun order td te => ⟨(hR order td te).1, ?_⟩⟩
  exact familyRealizations.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n}
    P N (R.models inner dual order td te) R.I A.b
    (@MixedScalar.Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A) hL
    (hR order td te).2

end MixedComponentScalarInputs

end Langlands.Endoscopy.CoTempered
