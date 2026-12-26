import Langlands.Endoscopy.CoTempered.MixedBounded
import Langlands.Endoscopy.CoTempered.MixedPredecessorProof
import Langlands.Endoscopy.CoTempered.JacquetCriterionProof

/-! # Constructing the family data for the mixed Jacquet string -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint
open Multiset hiding map_zero map_add
open scoped Classical
universe t v k i g r o w u a c h
namespace MixedBounded
variable {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    {C : StarChain φ p} {X : JacquetSpectrum.{w,c,h} W}
    (Y : InitialBounded.Segment X C.ρ C.d)

private theorem shortened_weight (l : ℕ) : Y.weight (JacquetBlocks.added C.ρ C.d (2*l)) ≤
    Y.weight (replicate (2*l) (C.ρ,C.d)) := by
  induction l with
  | zero => simp [JacquetBlocks.added]
  | succ l ih =>
    have step : JacquetBlocks.added C.ρ C.d (2*(l+1)) =
        JacquetBlocks.added C.ρ C.d (2*l) + JacquetBlocks.added C.ρ C.d 2 := by
      simp only [JacquetBlocks.added, Nat.mul_succ]
      split
      · rw [replicate_add]
      · rw [zero_add]
    rw [step, Nat.mul_succ, replicate_add, map_add, map_add]
    exact Nat.add_le_add ih Y.shrink

private theorem bound (σ : X.Rep) (hp : X.param σ = φ) (hc : C.CaseC) :
    Y.weight C.afterEven ≤ Y.cap := by
  obtain ⟨j,hj⟩ := hc.2.2.2
  have size : C.m - 2 = 2*(j-1) := by omega
  have le : replicate C.m (C.ρ,C.d) ≤ φ := le_count_iff_replicate_le.mp le_rfl
  have sum := congrArg Y.weight (tsub_add_cancel_of_le le)
  rw [map_add] at sum
  have dec := shortened_weight Y (j-1)
  have step : 2*(j-1)+2 = C.m := by have := hc.2.2.1; omega
  have extra := congrArg (fun n => Y.weight (replicate n (C.ρ,C.d))) step
  rw [replicate_add,map_add] at extra
  have hb := Y.bound σ
  rw [hp] at hb
  rw [StarChain.afterEven,map_add,size]
  omega

private def line (hb : Y.weight C.afterEven ≤ Y.cap)
    (hs : ∀ b, Y.weight (X.param b + JacquetBlocks.added C.ρ C.d 2) ≤ Y.cap →
      ∀ z, Y.B (atom (X.code b)) z ≤ 1) : MixedPredecessor.Line X C where
  A := Y.A
  L := Y.L
  R := Y.R
  B := Y.B
  pair := Y.pair
  faithful := Y.faithful
  remove ξ _ h := by
    obtain ⟨u,hu,hm⟩ := Y.remove ξ h
    exact ⟨u,hm,Y.source u hu,Y.simple u hu⟩
  first ξ _ := Y.first ξ
  short b h := by
    obtain ⟨q,hq⟩ := exists_add_of_le h
    rw [hq,map_add] at hb
    have hle : Y.weight (X.param b + JacquetBlocks.added C.ρ C.d 2) ≤ Y.cap := by omega
    exact ⟨Y.shortened b hle,hs b hle⟩

private theorem high_count (C : StarChain φ p) (e : ℕ) (he : C.d < e)
    (ht : e ≤ C.t) (hp : e % 2 = C.d % 2) :
    (C.afterEven + {(C.ρ,C.d)} + JacquetBlocks.added C.ρ C.d 1).count (C.ρ,e) = 1 := by
  have hn : C.d - 2 ≠ e := by omega
  have hu : e ≠ C.d - 2 := Ne.symm hn
  have hd : C.d ≠ e := he.ne
  have hd' : e ≠ C.d := Ne.symm hd
  unfold StarChain.afterEven JacquetBlocks.added
  split <;> simp [count_sub,count_replicate,hn,hu,hd,hd',C.single e he ht hp]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {T : JacquetTable B W} {H : TableJacquetData B E W}

private theorem rank (actual : H.Actual T.jac) {b : W} {d n : ℕ} {z : TableIrr B} {G : B.C.G}
    (route : ∀ M, H.Reaches b z.1 n M → M = G) (y : TableIrr B)
    (hy : (T.jac b d ^ n) (atom z) y ≠ 0) : ∃ q, tableFiber B G q = y := by
  obtain ⟨M,q⟩ := y
  have h : M = G := route _ (actual.reaches b d z n _ hy)
  subst M
  exact ⟨q,rfl⟩

private theorem second {b : W} {e : ℕ} (he : 2 ≤ e)
    (out : ∀ ξ, JacquetOccurrence.Outside T b ξ) (ξ : T.spectrum.Rep)
    (hc : (T.spectrum.param ξ).count (b,e) = 1)
    (D : T.spectrum.Top.{w,max o t,max (r+1) g v,i,o,max g (r+1)} ξ b e) :
    T.spectrum.power b e ξ 2 = 0 := by
  change (T.jac b e ^ (1+1)) (Finsupp.single (T.spectrum.code ξ) 1) = 0
  rw [pow_succ',Module.End.mul_apply]
  change T.jac b e (T.spectrum.power b e ξ 1) = 0
  by_cases h : T.spectrum.power b e ξ 1 = 0
  · rw [h]
    exact map_zero _
  obtain ⟨j,hj⟩ := D.of_nonzero (by rw [hc]; exact h)
  change T.spectrum.single b e ξ ((T.spectrum.param ξ).count (b,e)) = _ at hj
  rw [hc,T.spectrum.single_eq_some_iff] at hj
  rw [hj]
  apply out (D.target j) e he
  change (b,e) ∉ T.spectrum.param (D.target j)
  rw [D.lower_param,mem_lowerBlocks]
  rintro (⟨_,hne⟩ | ⟨_,_,eq⟩)
  · exact hne rfl
  · have h := congrArg Prod.snd eq
    change e = e - 2 at h
    omega

end MixedBounded
open MixedBounded

theorem mixedBounded : MixedBoundedStatement.{t,v,k,i,g,r,o,w,u,a} := by
  intro V grp top K B W dec E fld topE φ p T H A C σ I Y actual absent hs hp hc sep simple models higher
  have out : ∀ ξ, JacquetOccurrence.Outside T C.ρ ξ := by
    intro ξ e he hn
    obtain ⟨S,hS,hz⟩ := absent ξ C.ρ e he hn
    exact first_zero_of_transfer S hS hz ξ.occ
  refine ⟨out,?_⟩
  let start : A.spectrum.Rep := ⟨σ,hs⟩
  let Z := line Y (bound Y start hp hc) simple
  obtain ⟨D,pairs,τ,hshort,hτ,_⟩ := mixedPredecessor A.spectrum C Z start hc hp sep
  obtain ⟨M⟩ := models D.l D.s D.r τ D.size D.count D.origin D.induced hshort hτ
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
    exact high_count C e (by simpa using he) ht hpar
  · intro e he ht hpar
    refine ⟨(higher e he ht hpar).1,?_⟩
    intro ξ hξ
    have he' : 2 ≤ e := C.hd.trans he.le
    obtain ⟨U⟩ := T.top ξ C.ρ e he' (count_pos.mp (Nat.zero_lt_one.trans_eq hξ.symm))
    exact ⟨⟨U⟩,second he' out ξ hξ U⟩

end Langlands.Endoscopy.CoTempered
