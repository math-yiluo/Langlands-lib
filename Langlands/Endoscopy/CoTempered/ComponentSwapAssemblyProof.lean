import Langlands.Endoscopy.CoTempered.ComponentSwapAssembly
import Langlands.Endoscopy.Classification.LeviSignedTraceProof
import Langlands.Endoscopy.Classification.SwapDerivative

/-! # Constructing the swapped presentation and its operator comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates
universe u v w i g r o a l

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {x : Key K}

private theorem signedOfSimple (R : D.Operators) (p : B.Presentation x)
    (he : D.ECR2 p.residual) (hm : (B.packet p.residual).MultiplicityFree)
    (hs : SignedData R p) : Normalized R p ∧ ResidualScalars R p := by
  obtain ⟨laws, U, F, lifts, inv, prod⟩ := hs
  have act (k : (B.packet p.residual).Occ) :=
    PacketTable.Transfers.Operators.leviSignedTrace R p U F lifts inv he prod _ k rfl
      (fun _ hj => congrArg _ (hm (congrArg Subtype.val hj)))
  constructor
  · rintro ⟨_, k, rfl⟩
    exact ⟨(laws _).1, (laws _).2, (act k).2.2.2⟩
  · intro k b v
    exact ((act k).1 1 b).one_apply v

private theorem residualRange {G : Index (Quadratic W)} (p : B.Presentation x)
    (hx : InRange G x) (hc : p.residual.G.CoTempered p.residual.ψ) : InRange G p.residual := by
  by_cases ht : p.t = 0
  · rwa [p.empty ht]
  refine ⟨Or.inr ?_, hc⟩
  have hsum : 0 < (List.ofFn (fun j => B.C.dim (p.gl j))).sum := by
    apply List.sum_pos
    · intro n hn
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hn
      exact Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)
    · intro h
      exact ht (by simpa using congrArg List.length h)
  have hlt : p.residual.G.degree < x.G.degree := by rw [p.balance]; omega
  exact hx.1.elim (fun h => h ▸ hlt) (lt_trans hlt)

variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W))

private theorem temperedSimple (ht : L.ComponentTemperedInput G)
    (y : Key K) (hy : y.G.degree ≤ G.degree) (t : y.G.Tempered y.ψ) :
    (L.transfer K).ECR2 y ∧ ((L.table K).packet y).MultiplicityFree := by
  obtain ⟨H, eq, ψ⟩ := y
  subst K
  have h := ht H hy ψ t
  exact ⟨h.1.2.2, fun _ _ e => h.2.2.1.1 (Subtype.ext e)⟩

private theorem inRangeECR (hp : L.PacketInput G)
    (he : ∀ ψ, G.CoTempered ψ → (L.transfer G.extension).ECR2 (G.key ψ))
    (y : Key K) (hy : InRange G y) : (L.transfer K).ECR2 y := by
  obtain ⟨H, eq, ψ⟩ := y
  subst K
  rcases hy.1 with eq | lt
  · change H = G at eq
    subst H
    exact he ψ hy.2
  · exact (hp.2 H lt ψ).1.2.2

private theorem assignedSimple (ht : L.ComponentTemperedInput G)
    (U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} (L.table K) G.degree)
    (ha : U.Assigned) (y : Key K) (hy : InRange G y) :
    ((L.table K).packet y).MultiplicityFree := by
  have le : y.G.degree ≤ G.degree :=
    hy.1.elim (fun he => le_of_eq (congrArg Index.degree he)) le_of_lt
  let X := U.source y le hy.2
  have old := X.swap.old_simple (temperedSimple L G ht X.swap.original le X.swap.tempered).2
  obtain ⟨e, he, _⟩ := ha y le hy.2
  intro b b' hb
  obtain ⟨j, rfl⟩ := e.surjective b
  obtain ⟨j', rfl⟩ := e.surjective b'
  rw [he, he] at hb
  exact congrArg e (old (U.J.injective _ (show U.J.dual _ (X.swap.old.label j) =
    U.J.dual _ (X.swap.old.label j') from hb)))

end Langlands.Endoscopy.CoTempered
end

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates

universe u t v k i g r o a s z b v₁ v₂

namespace SwapComparison

variable (F : ComponentSwapAssemblyLemmas.{u,t,v,k,i,g,r,o,a,s,z,b,v₁,v₂})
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
/-- Proof of `ComponentSwapAssemblyStatement`: chart factors, normalization in the
range and the swapped presentations, with the multiplicity freeness needed by the
signed Levi trace taken from `ComponentTemperedInput`. -/
theorem componentSwapAssembly :
    ComponentSwapAssemblyStatement.{u,t,v,k,i,g,r,o,a,s,z,b,v₁,v₂} := by
  intro F hexp hrows V _ _ L G hL hT hE U hU A P M std H charts analysis
  let B := L.table G.extension
  let R := L.ops G.extension
  let C : BlockParameters B P.lift := ⟨M.rep, H.dual⟩
  have catalog := (F.catalog A C M.models P.base H.lift H.ground std.sign).2
  have presents := L.presents G.extension
  obtain ⟨res, fac⟩ := F.factor hexp hrows M.models presents catalog charts analysis
  refine ⟨fac, ?_, ?_⟩
  · intro x hx p
    have hy := residualRange p hx (res x hx p)
    exact signedOfSimple R p (inRangeECR L G hL hE _ hy) (assignedSimple L G hT U hU _ hy)
      (H.signed x hx p)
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
  obtain ⟨e, m⟩ := temperedSimple L G hT q.residual bound temp
  exact (signedOfSimple R q e m (cmp.signed one)).1

end Langlands.Endoscopy.CoTempered
