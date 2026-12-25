import Langlands.Endoscopy.CoTempered.SwapAssembly

/-! # Constructing the swapped presentation and its operator comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates

universe u t v k i g r o a s z b v₁ v₂

namespace SwapComparison

variable (F : SwapAssemblyLemmas.{u,t,v,k,i,g,r,o,a,s,z,b,v₁,v₂})
include F

private theorem descend {G : Type g} [Group G] [TopologicalSpace G]
    {V W : Type (max g r)} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {A : ρ.IntertwiningMap ρ} {T : σ.IntertwiningMap σ}
    (D : AubertModel.{g,max g r,z} ρ A σ T) (h : D.Descent) : D.FullEndomorphisms := by
  rcases h with ⟨stable, equiv | ⟨smooth, functor, outside⟩⟩
  · exact F.equivariance D stable equiv
  · exact (F.terminal.1 D smooth functor stable outside).1

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {D : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B} {R : D.Operators}
    {I : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}
    {X : B.AubertRow I x} {J : B.Duality} {p : B.Presentation x}
    {Y : B.AubertRow I p.residual} {q : B.Presentation X.swap.original}
    {h : q.residual = Y.swap.original}

set_option maxHeartbeats 1600000 in
private theorem images (cmp : SwapComparison.{t,v,k,i,g,r,o,a,s,z} X J p Y q R h) :
    ∀ e₀, AssignedBy Y J e₀ → ∀ Nt, R.Realizes q Nt →
      ∀ St : R.Splitting q Nt, InductionImages X J p Y q R h e₀ Nt St := by
  intro e₀ assigned Nt _ St
  rcases cmp.induction e₀ assigned with ⟨D, hd⟩ | hd
  · exact F.full X J p Y q R h D e₀ hd Nt St
  · exact F.terminal.2 X J p Y q R h e₀ hd Nt St

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem reflection {m : ℕ} {U : B.AubertFamily.{t,v,k,i,g,max g r,o,s} m}
    {hx : x.G.degree ≤ m} {c : x.G.CoTempered x.ψ}
    (Z : SwapGeometry R U hx c p)
    (cmp : SwapComparison.{t,v,k,i,g,r,o,a,s,z} (U.source x hx c) U.J p
      (U.source p.residual ((residualBound p).trans hx) Z.co) Z.q R Z.same)
    (norm : p.t = 1 → Normalized R Z.q) (one : p.t = 1) :
    SwapGeometry.Reflection.{t,v,k,i,g,max g r,o,a,s,z} Z := by
  refine ⟨norm one, ?_⟩
  intro e₀ assigned d
  exact (cmp.pieces one e₀ assigned d).imp fun _ hM =>
    hM.imp fun M h => ⟨descend F M h.1, h.2⟩

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem geometry {m : ℕ} (U : B.AubertFamily.{t,v,k,i,g,max g r,o,s} m)
    (hx : x.G.degree ≤ m) (c : x.G.CoTempered x.ψ) (p : B.Presentation x)
    (co : p.residual.G.CoTempered p.residual.ψ)
    (q : B.Presentation (U.source x hx c).swap.original) (ht : q.t = p.t)
    (h : q.residual = (U.source p.residual ((residualBound p).trans hx) co).swap.original)
    (align : Aligned (U.source x hx c) p
      (U.source p.residual ((residualBound p).trans hx) co) q h)
    (cmp : SwapComparison.{t,v,k,i,g,r,o,a,s,z} (U.source x hx c) U.J p
      (U.source p.residual ((residualBound p).trans hx) co) q R h)
    (norm : p.t = 1 → Normalized R q) :
    ∃ Z : SwapGeometry R U hx c p, p.t = 1 → SwapGeometry.Reflection.{t,v,k,i,g,max g r,o,a,s,z} Z := by
  let Z : SwapGeometry R U hx c p := ⟨co, q, ht, h, align, images F cmp⟩
  exact ⟨Z, reflection F Z cmp norm⟩

end SwapComparison

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem swapAssembly : SwapAssemblyStatement.{u,t,v,k,i,g,r,o,a,s,z,b,v₁,v₂} := by
  intro F hexp hrows V _ _ L G hL hT hE U hU A P M std H charts analysis
  let B := L.table G.extension
  let R := L.ops G.extension
  let C : BlockParameters B P.lift := ⟨M.rep, H.dual⟩
  have catalog := (F.catalog A C M.models P.base H.lift H.ground std.sign).2
  have presents := L.presents G.extension
  obtain ⟨res, fac⟩ := F.factor hexp hrows M.models presents catalog charts analysis
  have norm := F.normalization L G hL hT hE U hU
  refine ⟨fac, fun x hx p => (norm x p).1 hx (res x hx p) (H.signed x hx p), ?_⟩
  obtain ⟨σ, hs, _, exchange, _⟩ := F.exchange M A H.closed
  have move := F.presentation C M.models σ presents exchange
    (fun x => catalog.independent x.G x.field_eq)
  intro x hx p
  have co := res x hx p
  have hr := (residualBound p).trans hx.bound
  let X := U.source x hx.bound hx.2
  let Y := U.source p.residual hr co
  obtain ⟨q, ht, h, gl, align⟩ := move.2 X p Y
    (H.component σ hs x hx.bound hx.2) (H.component σ hs p.residual hr co)
  have cmp := H.compare σ hs x hx p co q ht h gl
  refine SwapComparison.geometry F (R := R) U hx.bound hx.2 p co q ht h align cmp ?_
  intro one
  have bound : q.residual.G.degree ≤ G.degree := by
    rw [h]
    exact hr
  have temp : q.residual.G.Tempered q.residual.ψ := by
    rw [h]
    exact Y.swap.tempered
  exact ((norm _ q).2 bound temp (cmp.signed one)).1

end Langlands.Endoscopy.CoTempered
