import Langlands.Endoscopy.Classification.LocalIndependenceProof
import Langlands.Endoscopy.CoTempered.MixedPlaneComparison
import Langlands.Endoscopy.CoTempered.StarDiagramProof
import Langlands.Endoscopy.CoTempered.SelectedApplicationProof
import Langlands.Endoscopy.CoTempered.SelectedStandardProof
import Langlands.Endoscopy.CoTempered.ClassicalDiagramProof
import Langlands.Endoscopy.CoTempered.StarScalarProof
import Langlands.Endoscopy.CoTempered.OneBlockProof
import Langlands.Endoscopy.CoTempered.StarMixedActionProof

/-! # The smaller mixed step with a directly indexed inner packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable.Transfers.Operators
open Packet Parameter MixedReplacement MainDiagram
open scoped Classical
universe u g r i o w t v k a l n f j₁ b e j m s

variable {V : Type t} [Group V] [TopologicalSpace V]

set_option maxHeartbeats 1800000 in
/-- A marked lower presentation with its analytic column and an inner
packet indexed directly by its occurrences. -/
structure MixedPlaneLift (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) {K : Option (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) where
  x : Key K
  y : Key K
  base : Key K
  z : Key K
  p : (L.table K).Presentation x
  N : p.Counts
  occ : N.Occ
  q : (L.table K).Presentation y
  H : q.Counts
  dual : W → W
  fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1
  glFixed : dual c.X.block = c.X.block
  X : StarData.{u,g,max g r,i,o}
  expansion : MixedGamma.Expansion c.X C X
  T : StarKeyData X (L.table K) p
  mark : StarMarked (L.ops K) S T N occ
  paired : X.I.act.IntertwiningMap X.I.act
  operator : HEq paired ((L.ops K).blockOp p T.one T.j p.flipAll
    (((L.table K).packet p.residual).toSupport occ.1)).selfMap
  column : StarColumn mark.hnt paired
  paths : StarPathsAt.{u,g,max g r,i,o,t,v,k,a,b,e,j,m,s} L p T column.maps
  gl : p.gl T.j = c.pres.gl c.T.j
  types : ∀ b, (L.table K).C.goodType ((L.table K).P x).group b ↔
    (L.table K).C.goodType ((L.table K).P c.key).group b
  residual : X.residual = c.X.D.residual
  generator : HEq X.eτ c.X.D.eτ
  degree : p.residual.G.degree = MixedReplacement.degree c.X.dim
    (MixedShift.replacement c.X C dual (fixed _ (C.mem C.d le_rfl C.dt rfl)) glFixed).blocks.residual
  models : MixedPlane (L.ops K) p N q H base z
    (MixedShift.replacement c.X C dual (fixed _ (C.mem C.d le_rfl C.dt rfl)) glFixed).blocks
  same : (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j) →
    Nonempty (MixedPlane.Same.{u,g,max g r,i,o,w,t,v,k,a,n,f,j₁} expansion occ models)

namespace MixedPlaneLift

private theorem singleDegree {t : ℕ} (f : Fin t → ℕ) (h : t = 1) (j : Fin t) :
    (List.ofFn f).sum = f j := by
  subst t
  fin_cases j
  simp

private theorem mixedFactsOfLT {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) {K : Option (Quadratic V)} {x : Key K}
    {G : Index (Quadratic V)} (packet : L.PacketInput G) (lt : x.G.degree < G.degree) :
    StarMixedFacts (L.ops K) x := by
  intro y hy
  cases y with
  | mk H eq ψ =>
    subst K
    have rel := packet.2 H (hy.trans_lt lt) ψ
    exact ⟨rel.1.1, localIndependence.2 _ _, rel.1.2.2, rel.2⟩

private theorem mixedDiagram
    {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {K : Option (Quadratic V)} {x : Key K} (packet : L.PacketInput x.G)
    {p : (L.table K).Presentation x} {N : p.Counts} {y : N.Occ}
    {X : StarData.{u,g,max g r,i,o}} {T : StarKeyData X (L.table K) p} {Λ : Type l}
    {S : StandardModules.{g,max g r,l} Λ} {ρ : Λ} {H : HNTRealization X S ρ}
    {paired : X.I.act.IntertwiningMap X.I.act} (C : StarColumn H paired)
    (hat : StarAt (L.ops K) p N y T C.maps)
    (paths : StarPathsAt.{u,g,max g r,i,o,t,v,k,a,b,e,j,m,s} L p T C.maps) :
    C.maps.Specialization ∧ Commutes C.maps.top paired C.maps.vertical X.factors.ratio := by
  cases x with
  | mk G eq ψ =>
    subst K
    let := X.nonarchimedean
    obtain ⟨countable, analytic⟩ := paths
    have test := starDiagram.{u,g,r,i,o,t,v,k,a,l,b,e,j,m,s} selectedApplication
      selectedStandard classicalDiagram starScalar L G ψ
      packet p N y T C hat analytic
    exact ⟨test.1, test.2.1⟩

variable {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {K : Option (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀}

set_option maxHeartbeats 1800000 in
/-- The smaller-rank packet hypothesis suffices for the mixed step in case (c). -/
theorem mixed (A : MixedPlaneLift.{u,g,r,i,o,w,t,v,k,a,l,n,f,j₁,b,e,j,m,s} L c C)
    (hc : C.CaseC) (packet : L.PacketInput c.key.G) :
    A.x.G.degree < c.key.G.degree ∧ StarPacketMixed (L.ops K) c.X := by
  have smaller : A.p.residual.G.degree < c.pres.residual.G.degree := by
    have hb := C.mem C.d le_rfl C.dt rfl
    let D := MixedShift.replacement c.X C A.dual (A.fixed _ hb) A.glFixed
    have ht := C.mem C.t C.dt le_rfl C.parity
    have hk : D.φ.count (D.ρ,D.d) = D.k + 2 := by
      change C.m = C.m - 2 + 2
      have := hc.2.2.1
      omega
    obtain ⟨_,_,_,hp,heq,_⟩ := mixedReplacement D c.X.dim (fun _ _ => True)
      (fun z hz => ⟨c.blocks.length_pos hz,A.fixed z hz,trivial⟩) C.hd C.dt C.parity.symm hk ht
      (c.blocks.dim_pos hb)
    rw [A.degree, c.T.degree₀, ← c.X.degree]
    change MixedReplacement.degree c.X.dim D.blocks.residual < D.originalDegree c.X.dim
    omega
  have lt : A.x.G.degree < c.key.G.degree := by
    rw [A.p.balance, c.pres.balance, singleDegree _ A.T.one A.T.j,
      singleDegree _ c.T.one c.T.j]
    simp only [A.gl]
    exact Nat.add_lt_add_right smaller _
  have facts := mixedFactsOfLT L packet lt
  have lower : L.PacketInput A.x.G :=
    ⟨fun ψ _ => packet.2 _ lt ψ, fun H h => packet.2 _ (h.trans lt)⟩
  have hat : StarAt (L.ops K) A.p A.N A.occ A.T A.column.maps := by
    have bin := A.mark.models.binary
    rw [A.mark.inducing] at bin
    obtain ⟨smooth, ind⟩ := bin
    exact ⟨A.mark.inducing, A.mark.ambient, smooth, ind, A.operator⟩
  obtain ⟨hs, hm⟩ := mixedDiagram L lower A.column hat A.paths
  have acts := (A.models.action A.mark.realizes facts).1
  refine ⟨lt, A.x, A.p, A.N, A.occ, A.X, A.T, A.column.maps, hat, acts, ?_, hs, hm, ?_⟩
  · rw [← A.T.degree₀, ← c.T.degree₀]
    exact smaller
  exact MixedPlane.equation c C hc A.expansion A.models A.mark.realizes facts A.T A.occ hat
    A.gl A.types A.residual A.generator A.same

end MixedPlaneLift

/-- Apply the scalar calculation at the marked smaller summand, then
transport it to the original packet member. -/
theorem StarPacketMixed.equation {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {W : Type w} {X : StarCaseData.{u,g,r,i,o,w} W}
    (h : StarPacketMixed R X) : X.D.Equation := by
  obtain ⟨_, p, N, j, _, T, M, hat, acts, _, spec, ⟨z, ext, _, paths⟩, compare⟩ := h
  exact compare ((starScalar M spec z ext paths).mp
    (starMixedAction oneBlock starSummand R p N j T M hat acts))

end Langlands.Endoscopy.CoTempered
