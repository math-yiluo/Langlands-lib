import Langlands.Endoscopy.CoTempered.MixedComponentTopFamily
import Langlands.Endoscopy.CoTempered.MixedAubertProof

/-! # The two marked strings at the top length -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet MixedReplacement MixedEndpoint
open Langlands.MoeglinWaldspurger
open scoped Classical
universe u g r i o w t v k a l h₀ f
namespace MixedComponentTop
open MixedTop MixedComponentTop

private theorem absent (replacement : MixedReplacementStatement.{w})
    {W : Type w} [DecidableEq W] {X : StarCaseData.{u,g,r,i,o,w} W}
    {C : StarChain X.φ₀ X.p₀} {dual : W → W} {hρ : dual C.ρ = C.ρ}
    {hg : dual X.block = X.block} (hc : C.CaseC) (self : ∀ z ∈ X.φ₀, dual z.1 = z.1)
    (pos : ∀ z ∈ X.φ₀, 0 < z.2) (e : ℕ) (ht : C.t ≤ e) (par : e % 2 = C.d % 2) :
    (C.ρ,e) ∉ natBlocks (MixedShift.replacement X C dual hρ hg).blocks.base := by
  have hm := hc.2.2.1
  have hd := C.hd
  have dt := C.dt
  have mult : X.φ₀.count (C.ρ,C.d) = C.m := rfl
  have bal : natBlocks (MixedShift.replacement X C dual hρ hg).blocks.base +
      (Multiset.replicate (C.m - 2 + 1) (C.ρ,C.d) + {(C.ρ,C.t)}) =
      X.φ₀ + (if 2 < C.d then Multiset.replicate (C.m - 2) (C.ρ,C.d-2) else 0) :=
    (replacement (MixedShift.replacement X C dual hρ hg) (fun _ => 1) (fun _ _ => True)
      (fun z hz => ⟨pos z hz,self z hz,trivial⟩) hd dt C.parity.symm
      (show X.φ₀.count (C.ρ,C.d) = C.m - 2 + 2 by omega)
      (C.mem C.t dt le_rfl C.parity) one_pos).2.1
  have low : Multiset.count (C.ρ,e)
      (if 2 < C.d then Multiset.replicate (C.m - 2) (C.ρ,C.d-2) else 0) = 0 := by
    split
    · rw [Multiset.count_eq_zero,Multiset.mem_replicate]
      rintro ⟨_,h⟩
      have he : e = C.d - 2 := congrArg Prod.snd h
      omega
    · exact Multiset.count_zero _
  have h := congrArg (Multiset.count (C.ρ,e)) bal
  simp only [Multiset.count_add] at h
  rw [low,Multiset.count_replicate,Multiset.count_singleton] at h
  rw [← Multiset.count_eq_zero]
  rcases ht.lt_or_eq with lt | rfl
  · have := Multiset.count_eq_zero.mpr (C.absent e lt par)
    omega
  · rcases dt.lt_or_eq with lt | eq
    · have := C.single C.t lt le_rfl C.parity
      simp only [ite_true] at h
      omega
    · rw [← eq] at h ⊢
      simp only [ite_true] at h
      omega

private theorem containsDual {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K} {p : B.Presentation x} {N : p.Counts}
    {q : B.Presentation y} {H : q.Counts} (J : MixedAubert.Comparison p N q H)
    (ind : B.Independent y) {G : Module.End ℕ (TableIrr B →₀ ℕ)} (inc : Contains G q H)
    (j : N.Occ) :
    G (atom ⟨(B.P q.residual).group,J.residual ((B.packet p.residual).label j.1)⟩)
      ⟨(B.P y).group,J.ambient ((B.packet x).label (N.matchOcc j))⟩ ≠ 0 := by
  have mem : J.ambient ((B.packet x).label (N.matchOcc j)) ∈
      summands (H.label (J.residual ((B.packet p.residual).label j.1))) := by
    rw [N.preserves j]
    change _ ∈ summands (H.label (J.residual ((B.packet p.residual).toSupport j.1).val))
    rw [← J.summands_eq ind ((B.packet p.residual).toSupport j.1)]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ _)
  obtain ⟨b,_,hb⟩ := Multiset.mem_map.mp mem
  rw [← hb]
  exact inc ⟨_,J.support _ ((B.packet p.residual).toSupport j.1).2⟩ b

end MixedComponentTop

set_option maxHeartbeats 5000000 in
theorem mixedComponentTopFamily : MixedComponentTopFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h₀,f} := by
  intro replacement V grp top K B J Λ S R W inst ok c C dual hρ hg x y z p N q H h L A d I ext
    sel X U s mark hc self fa fb line family inverse₀ inverse block ht p₀ prime F P D embed M a old new
  let j : N.Occ := ⟨sel.occ,s⟩
  have act : D.U.symm = I.run.U.symm := by
    apply Equiv.ext
    rintro ⟨G,π⟩
    exact (D.action G π).trans (I.source G π).symm
  let b := JacquetHead.project S D.line c.X.D.b D.z mark.hnt.m₀
  let neg : MixedOccurrence.Negative.{u,f,max (r+1) g v} F P D.ρ D.x D.N (fun e => C.t ≤ e) :=
    ⟨D.H.rel,fun m π rel y e _ he => D.H.extract m π rel y e trivial he⟩
  have hi : (fun a b : W => Classical.propDecidable (a = b)) = inst := Subsingleton.elim _ _
  refine ⟨p₀,prime,F,P,D.ρ,D.x,D.N,D.U,neg,b,D.z,M.G,M.Q,D.offset,?_,?_,?_,?_⟩
  · change D.H.rel b (D.U.symm ⟨(B.P q.residual).group,A.F.quotient a.1⟩)
    rw [act,← old,I.inverse,inverse₀]
    have hm := mark.hnt.standard₀
    rw [U.inducing,mark.inducing] at hm
    exact D.read (B.P p.residual).group ((B.packet p.residual).label sel.occ) mark.hnt.m₀ _
      mark.hnt.τ₀ hm.1 hm.2.1 (embed (B.P p.residual).group _ _ _ _ hm)
  · change D.H.rel (b + MixedPoints.doubled D.z (c.X.D.b / 2))
      (D.U.symm ⟨(B.P y).group,A.V.quotient (L.matchOcc a)⟩)
    rw [act,← new,inverse]
    have hm := mark.hnt.isStandardModule
    rw [U.ambient,mark.ambient,fa,fb] at hm
    have gl : D.line (S.dual mark.ρ) := by rw [line]; exact D.gl
    have read := D.read (B.P x).group ((B.packet x).label (N.matchOcc j))
      (mark.hnt.m₀.hnt mark.ρ c.X.D.factors.a c.X.D.factors.b) _
      (X.residual.packet.label X.residual.occ) hm.1 hm.2.1 (embed (B.P x).group _ _ _ _ hm)
    change D.H.rel (JacquetHead.project S D.line c.X.D.factors.b D.z _) _ at read
    rw [JacquetHead.project_hnt S D.line D.z _ _ gl _ _ c.X.gl] at read
    exact read
  · intro e he
    have co := D.commute e (le_trans C.hd (le_trans C.dt he))
    rw [block] at co
    exact co
  · refine ⟨?_,?_,?_,?_,fun e he hn hp π => M.param e he hn hp _ π,?_,?_,?_,M.pair,M.divided,
      M.commute,fun eq => M.endpoint eq _⟩
    · rw [family]
      exact I.factors _ _ (by rw [I.F.once]; exact one_ne_zero)
    · change M.G c.X.D.b (atom ⟨(B.P h.residual).group,(B.packet h.residual).label a.1⟩)
        ⟨(B.P z).group,(B.packet z).label (L.matchOcc a)⟩ ≠ 0
      rw [L.preserves a]
      exact M.inner ((B.packet h.residual).toSupport a.1) a.2
    · exact M.standard (L.matchOcc a) _ (by rw [A.V.once]; exact one_ne_zero)
    · rw [← old,← new]
      exact MixedComponentTop.containsDual A.J A.independent M.outer j
    · intro e he _ _ π mem
      rw [hi]
      exact I.T.top π C.ρ e (le_trans C.hd he) mem
    · intro e he hp
      have par : (I.E.occ a.1).param I.T.L = natBlocks
          (MixedShift.replacement c.X C dual hρ hg).blocks.base := sel.param
      change (C.ρ,e) ∉ (I.E.occ a.1).param I.T.L
      rw [par]
      exact MixedComponentTop.absent replacement hc self (fun _ hz => c.blocks.length_pos hz) e he hp
    · intro e he _
      rw [hi]
      have bound := D.positive (I.E.occ a.1) e (le_trans C.hd (le_trans C.dt he))
      rw [block] at bound
      exact bound

end Langlands.Endoscopy.CoTempered
