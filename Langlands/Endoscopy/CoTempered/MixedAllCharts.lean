import Langlands.Endoscopy.CoTempered.MixedAllSource
import Langlands.Endoscopy.CoTempered.MixedAmbientDegrees
import Langlands.Endoscopy.CoTempered.MixedChartedPrincipal
import Langlands.Endoscopy.CoTempered.MixedTemperedSignStatement

/-! # Charted families on the two sides of the mixed comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedAllCharts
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

section
open ECR PrincipalCuts MeasureTheory _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis TraceFormula
open Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj

/-- Two charts for the same normalized matching datum, with the six Levi properties
at the source of the induced change of keys for each row pair. -/
inductive Charted {nn : ℕ} {d : Fin nn → ℕ}
    (Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (a b : Key K) : Prop where
  | mk {hg : (B.P a).group = (B.P b).group}
    {L₀ : Type m} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
    [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
    [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
    {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)}
    {S : Stable E₀} {N : NormData α (Iso.refl T₀)} {M : MatchingData N Q S}
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    (C : ChartedKeys R.σ R.square R.ψ R.c D Z a b hg M)
    (levis : ∀ P : RowPair.{u,uc,ul} R.σ R.square R.continuous R.ψ R.c Z D a b,
      KeyChange.HasSourceLevis.{u,ul,t,v,k,i,g,r,o,a,z} (hK R.continuous C P).choose J)

end

/-- Outside the two marked labels a nonempty side is presented by a family of
common parity. It is tempered or has a single exceptional block of mixed shape. -/
def Side (a b : Key K) : Prop :=
  ToGL D a ∧ ∃ (nn : ℕ) (d : Fin nn → ℕ)
    (Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)),
    (∑ j, d j) = b.G.degree ∧ (∀ j, 0 < d j) ∧ (∃ ε, ∀ j, R.Parity (Z j) ε) ∧
    ((∀ j, TemperedA (Z j)) ∨ ∃ k, (∀ j, j ≠ k → TemperedA (Z j)) ∧
      Nonempty (MixedOperators.Shape (Z k))) ∧
    Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J Z a b
end

/-- General results on GL rows, their terminal signs and transport to the connected group. -/
structure Lemmas : Prop where
  rows : ArthurRowStatement.{u,uc,ul}
  mixed : MixedOrdinarySwapStatement.{u,uc,ul}
  tempered : MixedTemperedSignStatement.{u,uc,ul}
  square : TerminalSquareStatement.{u,ul,uc}
  principal : TransportXuStatement.{t,v,k,i,g,r,o,a,u,ul,z}
  shape : MixedBlockShapeStatement.{u}
  degrees : HattedDegreesStatement.{u,g,r,i,o,w,t,v,k,a,l}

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

/-- Charts for the whole and shortened hatted families and for each other
nonzero side requiring a principal comparison. -/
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
  rows : ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
    MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
    Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK ctx D₀ U.J Y.X
      ((D₀).choice P.y 0).pos.key ((D₀).choice P.x (T.move 0)).pos.key ∧
    Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK ctx D₀ U.J
      (fun j : Fin Y.m => Y.X j.castSucc) ((D₀).choice P.y s₁).pos.key ((D₀).choice P.x (T.move s₁)).pos.key
  matching : ∀ s, s = 0 ∨ s = s₁ →
    ToGL D₀ ((D₀).choice P.y s).pos.key ∧ FromGL D₀ ((D₀).choice P.x (T.move s)).pos.key
  zero : AtZero U.J
  pos : ∀ s, s ≠ 0 → s ≠ s₁ → ((D₀).choice P.y s).pos.key.G.degree ≠ 0 →
    Side.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK ctx D₀ U.J
      ((D₀).choice P.y s).pos.key ((D₀).choice P.x (T.move s)).pos.key
  neg : ∀ s, s ≠ 0 → s ≠ s₁ → ((D₀).choice P.y s).neg.key.G.degree ≠ 0 →
    let z := ((D₀).choice P.x (T.move s)).neg.key
    ¬ z.G.CoTempered z.ψ →
    Side.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK ctx D₀ U.J ((D₀).choice P.y s).neg.key z

end

/-- Construct the source data without assuming row pairs or signed principal comparisons. -/
def AllChartsStatement : Prop :=
  ∀ (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m}),
  Lemmas.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,z} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    {T : MixedAllMove.Data P} {U : (L.table K).AubertFamily.{t,v,k,i,g,r,o,n} G.degree}
    {X : StarData.{u,g,r,i,o}} {E : MixedGamma.Expansion c.X C X},
    MixedAllAlign.Aligned T G → Data.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n,m,z} (G := G) hK T U E →
    Nonempty (MixedAllSource.Data.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} (G := G) T U E)

/-- Apply the charted comparison at the specified move and duality to a property
of the selected family of packet rows. -/
theorem source {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    {T : MixedAllMove.Data P} {U : (L.table K).AubertFamily.{t,v,k,i,g,max g r,o,n} G.degree}
    {X : StarData.{u,g,max g r,i,o}} {E : MixedGamma.Expansion c.X C X} {M : (L.table K).Models}
    (hC : AllChartsStatement.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul,n,m,z})
    (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,max g r,o,a,m})
    (hl : Lemmas.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul,z})
    (h : AllSourceStatement.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul,n})
    (common : MixedAllCommon.AllCommonStatement.{u,g,max g r,i,o,w,t,v,k,a,l})
    (lem : MixedAllCommon.Lemmas.{g,max g r,i,o,t,v,k,a})
    (hat : MixedHattedStatement.{u,g,max g r,i,o,w,t,v,k}) (hc : C.CaseC)
    (A : MixedAllAlign.Aligned T G) (assigned : U.Assigned) (star : U.Star)
    (hm : MixedAllCommon.ModelsAt U.J M P.y P.x T.hG)
    (geom : MixedAllCommon.Geometry (L.transfer K) M P.y P.x T.move)
    (d : Data.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul,n,m,z} (G := G) hK T U E)
    (Q : MixedPairing.Comparison (L.transfer K) P.y P.x → Prop)
    (hq : ∀ R : MixedPairing.Comparison (L.transfer K) P.y P.x, R.move = T.move →
      (∀ π, HEq (R.dual π) (U.J.dual _ π)) → Q R) :
    MixedAllRows.Source.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} P U.J Q := by
  obtain ⟨dd⟩ := hC hK hl (G := G) (P := P) (U := U) (T := T) (E := E) A d
  exact MixedAllSource.source.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n}
    (G := G) (P := P) (U := U) (T := T) (E := E) (M := M)
    h common lem hat hc A assigned star hm geom dd Q hq

end Langlands.Endoscopy.CoTempered.MixedAllCharts
