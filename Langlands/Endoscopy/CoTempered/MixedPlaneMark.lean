import Langlands.Endoscopy.CoTempered.MixedPlaneComparison
import Langlands.Endoscopy.CoTempered.MixedSelect
import Langlands.Endoscopy.CoTempered.MixedMarked
import Langlands.Endoscopy.CoTempered.MixedCharacterProof
import Langlands.Endoscopy.CoTempered.JacquetAmbientProof
import Langlands.Endoscopy.CoTempered.JacquetCriterionProof
import Langlands.Endoscopy.CoTempered.JacquetWordProof

/-! # Recovering the inner plane sign from the enlarged Jacquet word -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Packet Parameter MixedReplacement MixedTail MixedEndpoint
open scoped Classical
universe u g r i o w t v k a l n h f
set_option maxHeartbeats 2400000

private theorem occurs {U : Type w} {J : ℕ → Module.End ℕ (U →₀ ℕ)}
    {d k s : ℕ} {a b : U} (H : MixedMarked.Embeds.{u,w,f} J d k s a b) (hd : 2 ≤ d) :
    JacquetWord.applyWord J d k s (atom a) b ≠ 0 := by
  obtain ⟨p,hp,F,T,ρ,x,G,hG,L,c,N,z,m,D,π,hπ,hτ,A,hx,hc,hD,hL,hsub,hex,ha,hb⟩ := H
  rw [← ha, ← hb]
  exact (jacquetWord F T ρ x G L c N d k s z D π hπ hτ hd hx hc hD hL hsub).2 A J hex

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y base z : Key K} {p : B.Presentation x} {N : p.Counts} {q : B.Presentation y} {H : q.Counts}
    (A : MixedPlane R p N q H base z (MixedShift.replacement c.X C dual hρ hg).blocks)
    (I : MixedSelect.Input.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg p.residual q.residual base A.d)
    (T : MixedPairing.Comparison J y x)

/-- Jacquet and block coordinates for the inner plane. Only the enlarged
standard modules need a covering property here. -/
structure Marked where
  length : c.X.D.b = 1
  empty : natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base = 0
  inverse₀ : ∀ v, I.P.dual (A.J.residual v) = v
  quotient : I.F.quotient = A.F.quotient
  inverse : ∀ v, T.dual (A.J.ambient v) = v
  amb : JacquetAmbient c I.T I.swap
  inputs : ∀ laws : amb.Laws, (amb.setting laws).Inputs
  ext : MixedTable.Fiber I.T.L z
  coord : (B.P z).I
  label : I.T.L.label z coord = (c.X.block,c.X.D.b)
  erase : A.U.erase (T.move.symm (p.component p.flipAll)) = Packet.e coord
  cover : ext.Covers A.V I.L (natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base +
    Multiset.replicate 2 (c.X.block,c.X.D.b))
  enlarged : ∀ D : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
      (I.T.system.cotValue (amb.dual c.y.2)),
    D.ρ = C.ρ → D.d = C.d → D.t = C.t → D.m = C.m → D.CaseC →
    Nonempty (MixedTail.Data.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
      I.T.spectrum D (amb.dual c.y.2) I.L)

variable {A I T}

private theorem readGenerator (D : Marked A I T) (j : (B.packet z).Occ) :
    B.sign z j (Packet.e D.coord) = TableOcc.gen I.T.L (D.ext.occ j) c.X.block c.X.D.b := by
  have he : TableOcc.gen I.T.L (D.ext.occ j) (I.T.L.label z D.coord).1
      (I.T.L.label z D.coord).2 = B.sign z j (Packet.e D.coord) := by
    apply TableOcc.gen_of_label
    intro k k' hkk
    exact congrArg (fun v => (B.packet z).pairing j v) ((B.P z).family.gen_eq (D.ext.reads k k' hkk))
  rw [D.label] at he
  exact he.symm

/-- Identify the same-type sign using the ambient negative embedding. The
length-one condition makes the lower derivative chain empty. -/
theorem Marked.same (D : Marked A I T)
    (tail : MixedTailStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r})
    (enlarge : MixedEnlargementStatement.{w,max o t,g,r})
    (hc : C.CaseC) (fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1)
    (sel : MixedSelect.Selected I) (j : N.Summand ((B.packet p.residual).label sel.occ))
    (second : MixedMarked.Embeds.{u,max (r+1) g v,f} (I.T.jac C.ρ) C.d (C.m-1) ((C.t-C.d)/2)
      (TableOcc.code (D.amb.dual c.y.2))
      ⟨(B.P y).group,A.J.ambient ((B.packet x).label (N.matchOcc ⟨sel.occ,j⟩))⟩)
    {Y : StarData.{u,g,r,i,o}} (E : MixedGamma.Expansion c.X C Y)
    (family : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl))
    (diag : MixedRank.Diagonal c.X.D.factors.lift family.X (MixedShift.replacement c.X C dual hρ hg).blocks)
    (norm : MixedSplit.Normalizations.{u,t,v,k,i,g,r,o,a,n} c.X.D.factors.lift E.A
      (swapRep c.X.D.factors.gl) c.X.D.factors.ψE c.X.D.factors.μ family T
      (T.move.symm (p.component p.flipAll))) :
    Nonempty (Same.{u,g,r,i,o,w,t,v,k,a,n,max o t,o} E ⟨sel.occ,j⟩ A) := by
  let Z := I.T.spectrum
  let ξ := D.amb.dual c.y.2
  let η : TableIrr B := ⟨(B.P y).group,A.J.ambient ((B.packet x).label (N.matchOcc ⟨sel.occ,j⟩))⟩
  have laws := jacquetAmbient D.amb
  have criterion : Z.system.Criterion :=
    jacquetCriterion Z (fun σ b e _ _ => TableOcc.gen_sq I.T.L σ b e) I.T.top
  have values : ∀ b e, (b,e) ∈ c.X.φ₀ → c.X.p₀ b e = Z.system.cotValue I.swap.occ b e := by
    intro b e he
    exact (I.swap.values c.lengthParity b e he).trans
      (congrArg (fun φ => correction φ b e * TableOcc.gen I.T.L I.swap.occ b e) I.swap.param.symm)
  have hd : c.X.D.b < C.d := by rw [D.length]; exact C.hd
  obtain ⟨B',h₁,h₂,h₃,h₄,hc',run⟩ := enlarge mixedReplacement mixedCharacter C dual
    (c.X.block,c.X.D.factors.b) hρ hg Z.system I.swap.occ ξ hc (.inr hd)
    (fun z hz => ⟨c.blocks.length_pos hz,fixed z hz⟩) I.swap.param values
    (laws.param c.y.2) (laws.restrict c.y.2) criterion
  obtain ⟨F⟩ := D.enlarged B' h₁ h₂ h₃ h₄ hc'
  obtain ⟨rule,bound⟩ := tail Z B' ξ I.L F criterion (laws.param c.y.2)
  obtain ⟨full,π,τ,hπ,hτ,param,gen⟩ := run F.even rule
  rw [← h₁,← h₂] at full
  have le := bound hc' full π τ hπ hτ
  have nonzero : I.L (atom (TableOcc.code τ)) η ≠ 0 := by
    have hw : word Z C ξ η ≠ 0 := occurs second C.hd
    have he : word Z B' ξ = word Z C ξ := by simp only [word,h₁,h₂,h₃,h₄]
    have aux {U : Type (max (r+1) g v)} {x y : U →₀ ℕ} {m : ℕ} {z : U}
        (hx : x z ≠ 0) (hle : x ≤ m • y) : y z ≠ 0 := by
      intro hy
      have hz := hle z
      rw [Finsupp.smul_apply,hy,smul_zero] at hz
      exact hx (Nat.eq_zero_of_le_zero hz)
    exact aux hw (he.symm.trans_le le)
  let σ := I.E.occ sel.j
  have empty : Z.system.param σ = 0 := sel.param.trans D.empty
  let M : MixedShift.Data.{u,g,r,i,o,w,max o t,o} c.X C := {
    S := Z.system, criterion := criterion, σ := I.swap.occ
    pos := fun _ h => c.blocks.length_pos h, param := I.swap.param
    values := I.swap.values c.lengthParity
    mark := D.amb.mark laws (D.inputs laws)
    dual := dual, selfDual := fixed, hρ := hρ, hg := hg
    σ' := σ, param' := sel.param
    gen' := by simp [empty]
    τ := τ
    paramτ := by rw [show Z.system.param σ = _ from sel.param]; exact param
    restrict := by simp [empty]
    endpoint := fun _ _ h => (hd.not_ge h).elim
    upper := by
      have h : ¬ (upperLengths (Z.system.param σ) c.X.block c.X.D.b).Nonempty := by
        simp [upperLengths_nonempty_iff,empty]
      simp [upperNeighbor,h]
    lower := by
      intro _ _
      have h : (c.X.D.b - lowerNeighbor (Z.system.param σ) c.X.block c.X.D.b) / 2 = 0 := by
        have := D.length
        omega
      rw [h,DerivativeSystem.chain_zero]
      simp
    choice := fun _ _ => gen }
  have inducing : A.J.residual ((B.packet p.residual).label sel.occ) = A.F.quotient sel.j := by
    rw [← D.quotient]
    exact I.P.dual.injective ((D.inverse₀ _).trans sel.label)
  refine ⟨⟨family,diag,T,_,norm,T.move.apply_symm_apply _,D.inverse _,sel.j,inducing,
    D.coord,D.erase,M,rfl,D.ext.occ,readGenerator D,?_⟩⟩
  intro b hb
  obtain ⟨b',v,hlabel,he,hv⟩ := D.cover τ param η nonzero
  have eq : A.J.ambient ((B.packet x).label (N.matchOcc ⟨sel.occ,j⟩)) = v :=
    eq_of_heq (Sigma.mk.inj he).2
  have hq : v = A.V.quotient b' := by
    by_contra hne
    exact A.V.positive b ((eq.symm.trans hb) ▸ A.V.other b' v hv hne)
  have hbb : b = b' := A.V.distinct (hb.symm.trans (eq.trans hq))
  exact (congrArg D.ext.occ hbb).trans hlabel.symm

end Langlands.Endoscopy.CoTempered.MixedPlane
