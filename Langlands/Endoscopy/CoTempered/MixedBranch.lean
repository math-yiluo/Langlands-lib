import Langlands.Endoscopy.CoTempered.MixedProducts
import Langlands.Endoscopy.CoTempered.MixedMarkedSplit
import Langlands.Endoscopy.CoTempered.JacquetChoiceA

/-! # The marked comparison for a distinguished block of good type -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l h₀ s₀ y₁ z₁ f j₁ z₂ uc ul
namespace MixedBranch

variable
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y z : Key K} {p : B.Presentation x} {N : p.Counts}
    {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts}
    {X : StarData.{u,g,r,i,o}}
    (E : MixedGamma.Expansion c.X C X)
    (A : MixedAction R p N q H h L (MixedShift.replacement c.X C dual hρ hg).blocks)
    {d : Key K} (I : MixedSelect.Input.{u,g,r,i,o,w,t,v,k,a,l,h₀} c C dual hρ hg
      p.residual q.residual h.residual d)
    (T : MixedPairing.Comparison J y x) (j : N.Occ)

set_option maxHeartbeats 1800000 in
/-- The field and factor inputs to the split comparison. The coefficient
on the empty negative side and that on the distinguished singleton are
specified separately. -/
structure Factors where
  parity : ℂ
  oldParity : ∀ i, HasParity c.X.D.factors.action (c.blocks.block i).A.val parity
  glParity : HasParity c.X.D.factors.action c.X.D.factors.gl.val parity
  σ : c.X.D.factors.E.field ≃ₐ[c.X.D.factors.F.Carrier] c.X.D.factors.E.field
  hσ : σ * σ = 1
  continuous : letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology; Continuous σ
  split : σ = 1 ↔ c.X.D.factors.lift = none
  ψW : AdditiveCharacter c.X.D.factors.F c.X.D.factors.E
  invariant : ∀ e, ψW (σ e) = ψW e
  cor : Correspondence.FullMap.{u,uc,max u ul}
    (c.X.D.factors.E.asPadicField (p := c.X.D.factors.p))
  full : Correspondence.IsFullCorrespondence (c.X.D.factors.E.asPadicField (p := c.X.D.factors.p)) cor
  zero : (T.neg 0).beta = 1
  singleton : (T.neg (T.move.symm (p.component p.flipAll))).beta =
    MixedCross.sign c.X.D.factors.lift (fun _ : Fin 1 => swapRep c.X.D.factors.gl)
  whole : ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
      MixedSplitInput.FactorInput.{u,uc,ul} σ hσ continuous ψW cor Y.X J (J.choice y 0).pos.eq
        (J.choice x (T.move 0)).pos.eq (T.pos 0)
  plus : ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
      MixedSplitInput.FactorInput.{u,uc,ul} σ hσ continuous ψW cor
        (fun i : Fin Y.m => Y.X i.castSucc) J
        (J.choice y (T.move.symm (p.component p.flipAll))).pos.eq
        (J.choice x (T.move (T.move.symm (p.component p.flipAll)))).pos.eq
        (T.pos (T.move.symm (p.component p.flipAll)))

/-- Compatibility of the two duality maps and the tempered induction
coordinates with the selected Jacquet table. -/
structure Table where
  inverse₀ : ∀ v, I.P.dual (A.J.residual v) = v
  inverse : ∀ v, T.dual (A.J.ambient v) = v
  read : ∀ v, I.run.U.symm ⟨(B.P y).group,v⟩ = ⟨(B.P x).group,T.dual v⟩
  amb : JacquetAmbient c I.T I.swap
  inputs : ∀ laws : amb.Laws, (amb.setting laws).Inputs
  ext : MixedTable.Fiber I.T.L z
  one : h.t = 1
  good : {j // B.C.goodType (B.P z).group (h.gl j)}
  keep : ∀ i, I.T.L.label z (h.keep i) = I.T.L.label h.residual i
  added : ∀ b, I.T.L.label z (h.places (.inr (good,b))) = (c.X.block,c.X.D.b)
  erase : A.U.erase (T.move.symm (p.component p.flipAll)) = e (h.places (.inr (good,false)))
  diff : (B.P q.residual).group ≠ (B.P y).group
  cover₀ : I.E.Covers A.F I.L (natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base)
  cover : ext.Covers A.V I.L (natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base +
    Multiset.replicate 2 (c.X.block,c.X.D.b))
  enlarged : (c.X.block ≠ C.ρ ∨ c.X.D.b < C.d) →
    ∀ D : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
      (I.T.system.cotValue (amb.dual c.y.2)),
    D.ρ = C.ρ → D.d = C.d → D.t = C.t → D.m = C.m → D.CaseC →
    Nonempty (MixedTail.Data.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
      (tableSpectrum B I.T.L I.T.code I.T.jac) D (amb.dual c.y.2) I.L)
  top : c.X.block = C.ρ → C.t ≤ c.X.D.b → ∀ a : L.Occ,
    A.J.residual ((B.packet p.residual).label j.1) = A.F.quotient a.1 →
    A.J.ambient ((B.packet x).label (N.matchOcc j)) = A.V.quotient (L.matchOcc a) →
    MixedLabel.AtTop.{u,w,max o t,max (r+1) g v,i,o,max g (r+1),f}
      (tableSpectrum B I.T.L I.T.code I.T.jac) C.ρ c.X.D.b C.d C.t I.L
      (I.E.occ a.1) (ext.occ (L.matchOcc a)) ⟨(B.P q.residual).group,A.F.quotient a.1⟩
      ⟨(B.P y).group,A.V.quotient (L.matchOcc a)⟩

end MixedBranch
open MixedBranch

set_option maxHeartbeats 2000000 in
/-- The selected inducing class, the two product models and the field
comparison supply the same-type input to the mixed scalar calculation. -/
def MixedBranchStatement : Prop :=
  MixedMarkedStatement.{u,g,r,i,o,w,t,v,k,a,l,max u ul,f,h₀} →
  JacquetAmbientStatement.{u,g,r,i,o,w,t,v,k,a,l,h₀} →
  MixedProductsStatement.{u,g,r,i,o,w,t,v,k,a,l,h₀,s₀,y₁,z₁,u,f,j₁,z₂} →
  MixedStandardStatement.{u,g,r,i,o,w,t,v,k,a,l,s₀,y₁,z₁} → MixedInsertionStatement.{g,r,l,z₂,j₁} →
  MixedMarkedSplitStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul} →
  MixedHattedStatement.{u,g,r,i,o,w,t,v,k} → MixedBlockShapeStatement.{u} →
  MixedOperatorsGLStatement.{u,uc,ul} →
  ∀
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y z : Key K} {p : B.Presentation x} {N : p.Counts}
    {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts}
    (A : MixedAction R p N q H h L (MixedShift.replacement c.X C dual hρ hg).blocks)
    {d : Key K} (I : MixedSelect.Input.{u,g,r,i,o,w,t,v,k,a,l,h₀} c C dual hρ hg
      p.residual q.residual h.residual d)
    (T : MixedPairing.Comparison J y x)
    (sel : MixedSelect.Selected I)
    (M : MixedMember.Input.{u,g,r,i,o,w,t,v,k,a,l,s₀,y₁,z₁} c C p N sel.occ)
    {X : StarData.{u,g,r,i,o}} (E : MixedGamma.Expansion c.X C X)
    {U : StarKeyData X B p} {j : N.Summand ((B.packet p.residual).label sel.occ)}
    (mark : StarMarked R S U N ⟨sel.occ,j⟩),
    C.CaseC → (∀ z ∈ c.X.φ₀, dual z.1 = z.1) → StarMixedFacts R x → y.G = x.G →
    X.factors = M.factors → X.residual = c.X.D.residual → mark.ρ = c.mark.ρ → mark.hnt.m₀ = M.m →
    ∀ (b : Λ) (basis : JacquetBasisA c C b), M.b = b →
    SimConj (fun t => (E.A.val t).val) (arthurBlock (basis.ρ C.ρ) (C.d - 1).toPNat' 2) →
    MixedProducts.First.{u,g,r,i,o,w,t,v,k,a,l,h₀,s₀,y₁,z₁,u,f} sel M →
    ((c.X.block ≠ C.ρ ∨ c.X.D.b < C.d) →
      MixedProducts.Second.{u,g,r,i,o,w,t,v,k,a,l,h₀,s₀,y₁,z₁,u,f,j₁,z₂} sel M X
        (N.matchOcc ⟨sel.occ,j⟩)) →
    Factors.{u,g,r,i,o,w,t,v,k,a,l,uc,ul} (p := p) (hρ := hρ) (hg := hg) E T →
    Table.{u,g,r,i,o,w,t,v,k,a,l,h₀,f} A I T ⟨sel.occ,j⟩ →
    Nonempty (MixedCase.Same.{u,g,r,i,o,w,t,v,k,a,l,max u ul,max o t,o}
      c C X E ⟨sel.occ,j⟩ A)

#check MixedBranchStatement
end Langlands.Endoscopy.CoTempered
