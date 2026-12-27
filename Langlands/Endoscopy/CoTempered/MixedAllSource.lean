import Langlands.Endoscopy.CoTempered.MixedAllCommon
import Langlands.Endoscopy.CoTempered.MixedAllRows

/-! # From ordered and principal transfers to the source for the mixed comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedAllSource
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open PacketTable MixedAmbientFamily MixedComparisonKeys
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Parameter.DualPairs
open scoped Classical
universe u g r i o w t v k a l uc ul n
set_option maxHeartbeats 4200000

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (D : B.Transfers.{t,v,k,i,g,r,o,a})

/-- Smooth transfer in the direction from the twisted GL group to the connected group. -/
def FromGL (b : Key K) : Prop := ∀ f, ∃ t, (D.L b).matching (D.L b).principal f t

/-- Principal matching partners on GL for all connected tests. -/
def ToGL (b : Key K) : Prop := ∀ t, ∃ f, (D.L b).matching (D.L b).principal f t

/-- Signed principal transfer at a pair of keys, without either packet identity. -/
def PrincipalComparison {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (H : F.TopologicalData)
    (J : B.Duality) (a b : Key K) : Prop :=
  ToGL D a ∧ ∃ β : ℂ, β ^ 2 = 1 ∧ ∃ Y : KeyChange.{g,r,i,o,t,v,k,a,u,ul} D H a b β,
    D.PrincipalAubert a J (D.L a).extendedTheta Y.twisted

/-- The action of duality and its sign on zero-degree keys. -/
def AtZero (J : B.Duality) : Prop :=
  ∀ b : Key K, b.G.degree = 0 → ∀ π, J.dual (B.P b).group π = π ∧ J.sign _ π = 1

end

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    (T : MixedAllMove.Data P) (U : (L.table K).AubertFamily.{t,v,k,i,g,r,o,n} G.degree)
    {X : StarData.{u,g,r,i,o}} (E : MixedGamma.Expansion c.X C X)
local notation "D₀" => L.transfer K
local notation "s₁" => T.move.symm (P.p.component P.p.flipAll)
local notation "H₀" => fieldData c.X.D.factors.F c.X.D.factors.E

/-- Input from the Weil models, the two distinguished GL rows and the remaining
principal comparisons. No principal comparison is required at an empty factor,
or on the other negative sides whenever a co-tempered row is available. -/
structure Data where
  σ : c.X.D.factors.E.field ≃ₐ[c.X.D.factors.F.Carrier] c.X.D.factors.E.field
  hσ : σ * σ = 1
  continuous : letI := (H₀).topology; Continuous σ
  split : σ = 1 ↔ c.X.D.factors.lift = none
  ψW : AdditiveCharacter c.X.D.factors.F c.X.D.factors.E
  invariant : ∀ e, ψW (σ e) = ψW e
  cor : Correspondence.FullMap.{u,uc,max u ul}
    (c.X.D.factors.E.asPadicField (p := c.X.D.factors.p))
  full : Correspondence.IsFullCorrespondence
    (c.X.D.factors.E.asPadicField (p := c.X.D.factors.p)) cor
  classes : U.R.Class ≃ IrreducibleBasis.{u,0} (weilSubgroup c.X.D.factors.F c.X.D.factors.E)
  classes_dual : ∀ cl, (match c.X.D.factors.lift with
    | none => dualBasisEquiv (classes cl)
    | some q => q.conjugateDual (classes cl)) = classes (U.R.dual cl)
  classes_block : (U.R.classes (c.pres.gl c.T.j)).map classes = infinitesimalClasses (aClassOf c.X.D.factors.gl)
  parity : ℂ
  oldParity : ∀ j, HasParity c.X.D.factors.action (c.blocks.block j).A.val parity
  glParity : HasParity c.X.D.factors.action c.X.D.factors.gl.val parity
  τ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim b)
  trivial : ∀ b (y : SL₂), (τ b).val (1, y) = 1
  constituent : matrixConstituents (wdWeil (artinNorm c.X.D.factors.F c.X.D.factors.E) (τ C.ρ)) =
    {c.blocks.basis C.ρ}
  mixed : SimConj (fun t => (E.A.val t).val) (arthurBlock (τ C.ρ) (C.d - 1).toPNat' 2)
  rows : ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
    MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
    PositiveRows.{u,g,r,i,o,t,v,k,a,uc,ul} σ hσ continuous ψW cor D₀ U.J Y.X
      ((D₀).choice P.y 0).pos.key ((D₀).choice P.x (T.move 0)).pos.key ∧
    PositiveRows.{u,g,r,i,o,t,v,k,a,uc,ul} σ hσ continuous ψW cor D₀ U.J
      (fun j : Fin Y.m => Y.X j.castSucc) ((D₀).choice P.y s₁).pos.key ((D₀).choice P.x (T.move s₁)).pos.key
  matching : ∀ s, s = 0 ∨ s = s₁ →
    ToGL D₀ ((D₀).choice P.y s).pos.key ∧ FromGL D₀ ((D₀).choice P.x (T.move s)).pos.key
  zero : AtZero U.J
  pos : ∀ s, s ≠ 0 → s ≠ s₁ → ((D₀).choice P.y s).pos.key.G.degree ≠ 0 →
    PrincipalComparison.{u,g,r,i,o,t,v,k,a,ul} D₀ H₀ U.J
      ((D₀).choice P.y s).pos.key ((D₀).choice P.x (T.move s)).pos.key
  neg : ∀ s, s ≠ 0 → s ≠ s₁ → ((D₀).choice P.y s).neg.key.G.degree ≠ 0 →
    let z := ((D₀).choice P.x (T.move s)).neg.key
    ¬ z.G.CoTempered z.ψ →
    PrincipalComparison.{u,g,r,i,o,t,v,k,a,ul} D₀ H₀ U.J ((D₀).choice P.y s).neg.key z

end

/-- Produce all scalar comparison inputs for the specified exchange and duality. -/
def AllSourceStatement : Prop :=
  MixedAllCommon.AllCommonStatement.{u,g,r,i,o,w,t,v,k,a,l} →
  MixedAllCommon.Lemmas.{g,r,i,o,t,v,k,a} → MixedHattedStatement.{u,g,r,i,o,w,t,v,k} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    {T : MixedAllMove.Data P} {U : (L.table K).AubertFamily.{t,v,k,i,g,r,o,n} G.degree}
    {X : StarData.{u,g,r,i,o}} {E : MixedGamma.Expansion c.X C X} {M : (L.table K).Models},
    C.CaseC → MixedAllAlign.Aligned T G → U.Assigned → U.Star →
    MixedAllCommon.ModelsAt U.J M P.y P.x T.hG →
    MixedAllCommon.Geometry (L.transfer K) M P.y P.x T.move →
    Data.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} (G := G) T U E →
    Nonempty (MixedAllBranch.Inputs.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n}
      (J := L.transfer K) (y := P.y) (p := P.p) (hρ := hρ) (hg := hg) E U.J T.move)

/-- Pass the prescribed component map and duality through to the comparison used
for the selected family of packet rows. -/
theorem source {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    {T : MixedAllMove.Data P} {U : (L.table K).AubertFamily.{t,v,k,i,g,max g r,o,n} G.degree}
    {X : StarData.{u,g,max g r,i,o}} {E : MixedGamma.Expansion c.X C X} {M : (L.table K).Models}
    (h : AllSourceStatement.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul,n})
    (common : MixedAllCommon.AllCommonStatement.{u,g,max g r,i,o,w,t,v,k,a,l})
    (lem : MixedAllCommon.Lemmas.{g,max g r,i,o,t,v,k,a})
    (hat : MixedHattedStatement.{u,g,max g r,i,o,w,t,v,k}) (hc : C.CaseC)
    (A : MixedAllAlign.Aligned T G) (assigned : U.Assigned) (star : U.Star)
    (hm : MixedAllCommon.ModelsAt U.J M P.y P.x T.hG)
    (geom : MixedAllCommon.Geometry (L.transfer K) M P.y P.x T.move)
    (d : Data.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul,n} (G := G) T U E)
    (Q : MixedPairing.Comparison (L.transfer K) P.y P.x → Prop)
    (hq : ∀ R : MixedPairing.Comparison (L.transfer K) P.y P.x, R.move = T.move →
      (∀ π, HEq (R.dual π) (U.J.dual _ π)) → Q R) :
    MixedAllRows.Source.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} P U.J Q :=
  ⟨X, E, T.move, h common lem hat hc A assigned star hm geom d, hq⟩

end Langlands.Endoscopy.CoTempered.MixedAllSource
