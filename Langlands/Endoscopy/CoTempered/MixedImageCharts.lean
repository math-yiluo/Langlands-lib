import Langlands.Endoscopy.CoTempered.MixedImageFactors
import Langlands.Endoscopy.CoTempered.MixedAllCharts

/-! # A uniform mixed comparison from charted rows on the invariant image -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedImageCharts
open MixedAllCharts
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open PacketTable MixedAmbientFamily MixedComparisonKeys MixedKeyRows MixedAllSource
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Parameter.DualPairs
open scoped Classical
universe u g r i o w t v k a l uc ul n m z
set_option maxHeartbeats 4200000

section
variable (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (R : MixedOperators.RowContext.{u,uc,ul} F E)
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (D : B.Transfers.{t,v,k,i,g,r,o,a}) (J : B.Duality)

/-- Charted lists with principal transfer required only on the projected source tests. -/
def Listed (a b : Key K) : Prop :=
  MixedImageFactors.Projected D a ∧ ∃ (nn : ℕ) (d : Fin nn → ℕ)
    (Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)),
    (∑ j, d j) = b.G.degree ∧ (∀ j, 0 < d j) ∧ (∃ ε, ∀ j, R.Parity (Z j) ε) ∧
    ((∀ j, TemperedA (Z j)) ∨ ∃ k, (∀ j, j ≠ k → TemperedA (Z j)) ∧
      Nonempty (MixedOperators.Shape (Z k))) ∧
    Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J Z a b
end

section
variable (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m})
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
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

/-- A single hatted list suffices. At each marked target it is enough to
have one detecting match. -/
structure Data where
  ctx : MixedOperators.RowContext.{u,uc,ul} c.X.D.factors.F c.X.D.factors.E
  lift : ctx.lift = c.X.D.factors.lift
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
  Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl)
  hatted : MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y
  rows :
    Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK ctx D₀ U.J Y.X
      ((D₀).choice P.y 0).pos.key ((D₀).choice P.x (T.move 0)).pos.key ∧
    Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK ctx D₀ U.J
      (fun j : Fin Y.m => Y.X j.castSucc) ((D₀).choice P.y s₁).pos.key ((D₀).choice P.x (T.move s₁)).pos.key
  matching : ∀ s, s = 0 ∨ s = s₁ →
    MixedImageFactors.Projected D₀ ((D₀).choice P.y s).pos.key ∧ MixedFactorSign.Nonvanishing D₀ ((D₀).choice P.x (T.move s)).pos.key
  zero : AtZero U.J
  pos : ∀ s, s ≠ 0 → s ≠ s₁ → ((D₀).choice P.y s).pos.key.G.degree ≠ 0 →
    Listed.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK ctx D₀ U.J
      ((D₀).choice P.y s).pos.key ((D₀).choice P.x (T.move s)).pos.key
  neg : ∀ s, s ≠ 0 → s ≠ s₁ → ((D₀).choice P.y s).neg.key.G.degree ≠ 0 →
    let z := ((D₀).choice P.x (T.move s)).neg.key
    ¬ z.G.CoTempered z.ψ →
    Listed.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK ctx D₀ U.J ((D₀).choice P.y s).neg.key z

end

/-- Inputs from the comparison at all labels, on the given charts. -/
structure Results : Prop where
  charts : MixedAllCharts.Lemmas.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,z}
  common : MixedAllCommon.AllCommonStatement.{u,g,r,i,o,w,t,v,k,a,l}
  commonLemmas : MixedAllCommon.Lemmas.{g,r,i,o,t,v,k,a}
  factors : MixedImageFactorsStatement.{t,v,k,i,g,r,o,a,n,u,ul}
  compare : MixedComparisonStatement.{t,v,k,i,g,r,o,a}
  projected : MixedPrincipalImage.FactorStatement.{t,v,k,i,g,r,o,a,u,ul}
  transport : TransportMatchingStatement.{t,v,k,i,g,r,o,a,u,ul}

end Langlands.Endoscopy.CoTempered.MixedImageCharts
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open PacketTable MixedImageCharts MixedAmbientFamily MixedComparisonKeys MixedKeyRows
universe u g r i o w t v k a l uc ul n m z
set_option maxHeartbeats 4200000

/-- Use the two terminal signs at the marked labels in a single comparison
which supplies the scalar inputs for every expansion of this chain. -/
def MixedImageChartsStatement : Prop :=
  ∀ (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m})
    (_h : Results.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n,z})
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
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
    Data.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n,m,z} (G := G) hK T U E →
    ∃ Q : MixedPairing.Comparison (L.transfer K) P.y P.x, Q.move = T.move ∧
      (∀ π, HEq (Q.dual π) (U.J.dual _ π)) ∧ Q.sign = U.J.sign _ ∧
      ∀ {X' : StarData.{u,g,r,i,o}} (E' : MixedGamma.Expansion c.X C X'),
        Nonempty (MixedBranch.Factors.{u,g,r,i,o,w,t,v,k,a,l,uc,ul}
          (p := P.p) (hρ := hρ) (hg := hg) E' Q)

#check MixedImageChartsStatement
end Langlands.Endoscopy.CoTempered
