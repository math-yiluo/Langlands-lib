import Langlands.Endoscopy.CoTempered.StarPacketC

/-! # Applying the smaller-degree packet hypothesis in the mixed case -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable.Transfers.Operators
open Packet Parameter MixedReplacement MainDiagram
open scoped Classical
universe u g r i o w t v k a l n f j₁ b e j m s

private theorem singleDegree {t : ℕ} (f : Fin t → ℕ) (h : t = 1) (j : Fin t) :
    (List.ofFn f).sum = f j := by
  subst t
  fin_cases j
  simp

private theorem mixedFactsOfLT {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) {K : Option (Quadratic V)} {x : Key K}
    {G : Index (Quadratic V)} (packet : L.PacketInput G) (lt : x.G.degree < G.degree)
    (ind : LocalIndependenceStatement.{t,v,k,i,g,r,o}) :
    StarMixedFacts (L.ops K) x := by
  intro y hy
  cases y with
  | mk H eq ψ =>
    subst K
    have rel := packet.2 H (hy.trans_lt lt) ψ
    exact ⟨rel.1.1, ind.2 _ _, rel.1.2.2, rel.2⟩

private theorem mixedDiagram (lem : StarCaseCLemmas.{u,g,r,i,o,w,t,v,k,a,l,n,f,j₁,b,e,j,m,s})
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
    have test := lem.diagram lem.image lem.standard lem.classicalDiagram lem.scalar L G ψ
      packet p N y T C hat analytic
    exact ⟨test.1, test.2.1⟩

set_option maxHeartbeats 1800000 in
theorem starPacketC : StarPacketCStatement.{u,g,r,i,o,w,t,v,k,a,l,n,f,j₁,b,e,j,m,s} := by
  intro lem V _ _ L K Λ S W _ ok c C hc packet A
  have smaller : A.p.residual.G.degree < c.pres.residual.G.degree := by
    have hb := C.mem C.d le_rfl C.dt rfl
    let D := MixedShift.replacement c.X C A.dual (A.fixed _ hb) A.glFixed
    have ht := C.mem C.t C.dt le_rfl C.parity
    have hk : D.φ.count (D.ρ,D.d) = D.k + 2 := by
      change C.m = C.m - 2 + 2
      have := hc.2.2.1
      omega
    obtain ⟨_,_,_,hp,heq,_⟩ := lem.replacement D c.X.dim (fun _ _ => True)
      (fun z hz => ⟨c.blocks.length_pos hz,A.fixed z hz,trivial⟩) C.hd C.dt C.parity.symm hk ht
      (c.blocks.dim_pos hb)
    rw [A.degree, c.T.degree₀, ← c.X.degree]
    change degree c.X.dim D.blocks.residual < D.originalDegree c.X.dim
    omega
  have lt : A.x.G.degree < c.key.G.degree := by
    rw [A.p.balance, c.pres.balance, singleDegree _ A.T.one A.T.j,
      singleDegree _ c.T.one c.T.j]
    simp only [A.gl]
    exact Nat.add_lt_add_right smaller _
  have facts := mixedFactsOfLT L packet lt lem.independent
  have lower : L.PacketInput A.x.G :=
    ⟨fun ψ _ => packet.2 _ lt ψ, fun H h => packet.2 _ (h.trans lt)⟩
  have hat : StarAt (L.ops K) A.p A.N A.occ A.T A.column.maps := by
    have bin := A.mark.models.binary
    rw [A.mark.inducing] at bin
    obtain ⟨smooth, ind⟩ := bin
    exact ⟨A.mark.inducing, A.mark.ambient, smooth, ind, A.operator⟩
  obtain ⟨hs, hm⟩ := mixedDiagram lem L lower A.column hat A.paths
  exact ⟨lt, lem.mixed lem.replacement lem.action lem.head lem.realize lem.aubert lem.order
    lem.acts lem.sign lem.transition lem.cross lem.pairing lem.rank lem.split lem.shift
    lem.opposite lem.gamma lem.initial lem.raw lem.zeta lem.summand c C hc A.X A.expansion
    A.p A.N A.occ A.q A.H A.h A.counts A.dual A.glFixed (A.fixed _ (C.mem C.d le_rfl C.dt rfl))
    (A.models.action A.mark.realizes facts) A.T A.column.maps A.fixed hat A.degree hs hm
    A.gl A.types A.residual A.generator (A.same facts)⟩

end Langlands.Endoscopy.CoTempered
