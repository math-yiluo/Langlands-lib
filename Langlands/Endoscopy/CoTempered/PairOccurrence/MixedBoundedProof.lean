import Langlands.Endoscopy.CoTempered.MixedBoundedProof
import Langlands.Endoscopy.CoTempered.PairOccurrence.MixedBounded

/-! # The bounded comparison using the predecessor occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.PairOccurrence
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint
open Multiset hiding map_zero map_add
open scoped Classical
universe t v k i g r o w u a c h
open private MixedBounded.line MixedBounded.bound MixedBounded.rank MixedBounded.high_count
  MixedBounded.second from Langlands.Endoscopy.CoTempered.MixedBoundedProof

theorem mixedBounded : MixedBoundedStatement.{t,v,k,i,g,r,o,w,u,a} := by
  intro V grp top K B W dec E fld topE φ p T H A C σ I Y actual absent hs hp hc sep simple models higher
  have out : ∀ ξ, JacquetOccurrence.Outside T C.ρ ξ := by
    intro ξ e he hn
    obtain ⟨S,hS,hz⟩ := absent ξ C.ρ e he hn
    exact first_zero_of_transfer S hS hz ξ.occ
  refine ⟨out,?_⟩
  let start : A.spectrum.Rep := ⟨σ,hs⟩
  let Z := MixedBounded.line Y (MixedBounded.bound Y start hp hc) simple
  obtain ⟨D,pairs,τ,hshort,hτ,_⟩ := mixedPredecessor A.spectrum C Z start hc hp sep
  obtain ⟨M⟩ := models D.l D.s D.r τ D.size D.count D.origin pairs.occurs D.induced hshort hτ
  obtain ⟨G,cusp⟩ := Y.cuspidal
  obtain ⟨Q⟩ := T.top σ C.ρ C.d C.hd (hp ▸ C.mem _ le_rfl C.dt rfl)
  let R : EvenStandard.{g,r,g,r} A.spectrum.system A.spectrum.code (σ := start)
      D.previous D.r C.afterEven (B.Y.group M.G) M.P := {
    small := B.Y.group M.small
    src := tableFiber B M.small
    tgt := tableFiber B M.G
    N₀ := M.N₀
    N := M.N
    induce := M.induce
    sourceRank := by
      intro y hy
      apply MixedBounded.rank actual (z := D.s.val.code) (d := C.d) M.source y
      rw [pow_one]
      exact hy
    targetRank := MixedBounded.rank actual (z := σ.code) (d := C.d) M.target
    reciprocity := M.reciprocity
    transport := M.transport
    realize := M.realize
    reorder := by
      intro π h hπ
      have eq : τ = π := A.spectrum.code.injective
        (Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) (hshort.symm.trans hπ))
      subst π
      exact M.reorder
    θ := M.θ
    mvw := M.mvw
    negative := M.negative }
  have col : ∀ π h (z : B.S.Irr M.G), z.val = (M.P π h).label →
      ∃ v, I (atom π.val.code) = atom (tableFiber B M.G z) + v ∧
        Pure (fun u => ∃ ξ : TableOcc B, ξ.code = u ∧ ξ.param T.L =
          C.afterEven + {(C.ρ,C.d)} + JacquetBlocks.added C.ρ C.d 1) v := by
    intro π h z hz
    obtain ⟨q,v,hq,hv,hpure⟩ := M.column π h
    have eq : z = q := Subtype.ext (hz.trans hq.symm)
    exact ⟨v,eq.symm ▸ hv,hpure⟩
  let J : MixedTail.FamilyData.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
      T.spectrum C σ I := {
    top := Q
    P := D.previous
    adjoint := G
    cusp := cusp
    scope := A
    start := hs
    s := D.s
    r := D.r
    pairs := pairs
    G := B.Y.group M.G
    standard := M.P
    E := R
    occurs := by
      intro π h z hz
      obtain ⟨v,hv,_⟩ := col π h z hz
      change I (atom π.val.code) (tableFiber B M.G z) ≠ 0
      rw [hv,Finsupp.add_apply,atom,Finsupp.single_eq_same]
      omega
    commute := fun e he ht hpar => (higher e he ht hpar).2 }
  refine ⟨J,rfl,⟨?_,?_⟩⟩
  · intro π h z hz y hy hne
    obtain ⟨v,hv,pure⟩ := col π h z hz
    change I (atom π.val.code) y ≠ 0 at hy
    change y ≠ tableFiber B M.G z at hne
    erw [hv,Finsupp.add_apply,atom,Finsupp.single_eq_of_ne hne,zero_add] at hy
    obtain ⟨ξ,hξ,hpξ⟩ := pure y hy
    refine ⟨ξ,hξ,?_⟩
    intro e he ht hpar
    change (ξ.param T.L).count (C.ρ,e) = 1
    rw [hpξ]
    exact MixedBounded.high_count C e (by simpa using he) ht hpar
  · intro e he ht hpar
    refine ⟨(higher e he ht hpar).1,?_⟩
    intro ξ hξ
    have he' : 2 ≤ e := C.hd.trans he.le
    obtain ⟨U⟩ := T.top ξ C.ρ e he' (count_pos.mp (Nat.zero_lt_one.trans_eq hξ.symm))
    exact ⟨⟨U⟩,MixedBounded.second he' out ξ hξ U⟩

end Langlands.Endoscopy.CoTempered.PairOccurrence
