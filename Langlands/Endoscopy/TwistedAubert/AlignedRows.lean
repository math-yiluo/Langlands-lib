import Langlands.Endoscopy.TwistedAubert.CoarseCutoff
import Langlands.Endoscopy.TwistedAubert.CoarseOrbits
import Langlands.Endoscopy.TwistedAubert.ProperPlacements

/-! # Recovering the partner of a whole cell from outer columns and row contents -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric Aubert.ActualCutComplex
universe u v w
variable {n r : ℕ} {B C : BlockShape n} {P : PairSizes n r}
    {σ : Equiv.Perm (Fin B.length)} {α : Type*}

/-- The multiset of labels in a row, with repetitions. -/
def RowAssignment.content (x : RowAssignment B C) (ρ : Fin B.length → α) (k : Fin C.length) :
    Multiset α := ∑ j, if x.val j = k then {ρ j} else 0

namespace ColumnOrbits
variable {L : ColumnOrbits B σ P} {x y : RowAssignment B C}

theorem Aligned.reflects (h : L.Aligned x y) (ρ : Fin B.length → α)
    (hinj : Function.Injective (fun a => ρ (L.index (.inr a))))
    (he : ∀ k, x.content ρ k = y.content (ρ ∘ σ) k.rev) :
    ∀ j, y.val (σ j) = (x.val j).rev := by
  intro j
  obtain ⟨(⟨i,b⟩|a),rfl⟩ := L.index.surjective j
  · rw [L.pair,h i b]
  rw [L.fixed]
  let k := x.val (L.index (.inr a))
  have hm := he k
  unfold RowAssignment.content at hm
  conv_rhs at hm => rw [← Equiv.sum_comp σ]
  simp only [Function.comp_apply,L.twice] at hm
  conv_lhs at hm => rw [← Equiv.sum_comp L.index,Fintype.sum_sum_type]
  conv_rhs at hm => rw [← Equiv.sum_comp L.index,Fintype.sum_sum_type]
  have hp : (∑ p : Fin r × Bool, if x.val (L.index (.inl p)) = k then
      ({ρ (L.index (.inl p))} : Multiset α) else 0) =
      ∑ p : Fin r × Bool, if y.val (σ (L.index (.inl p))) = k.rev then
        ({ρ (L.index (.inl p))} : Multiset α) else 0 := by
    apply Finset.sum_congr rfl
    rintro ⟨i,b⟩ _
    simp only [L.pair, h i b, Fin.rev_injective.eq_iff]
  rw [hp] at hm
  have hc := add_left_cancel hm
  have hx : ρ (L.index (.inr a)) ∈ ∑ b : Fin L.t, if x.val (L.index (.inr b)) = k then
      ({ρ (L.index (.inr b))} : Multiset α) else 0 := by
    exact Multiset.mem_sum.mpr ⟨a,Finset.mem_univ _,by simp [k]⟩
  rw [hc] at hx
  obtain ⟨b,_,hb⟩ := Multiset.mem_sum.mp hx
  split_ifs at hb with hy
  · have hab : a = b := hinj (Multiset.mem_singleton.mp hb)
    subst b
    rwa [L.fixed] at hy
  · exact (Multiset.notMem_zero _ hb).elim

theorem Aligned.partner_of_content {s : Cuts n} {k : ℕ}
    {x y : RowAssignment B (shape s)} (h : L.Aligned x y)
    (e : Fin k ≃ MinimalRepresentatives B (shape s)) (hs : reflect s = s)
    (i j : Fin k) (hi : x.cell.val = e i) (hj : y.cell.val = e j) (ρ : Fin B.length → α)
    (hinj : Function.Injective (fun a => ρ (L.index (.inr a))))
    (he : ∀ l, x.content ρ l = y.content (ρ ∘ σ) l.rev) : j = L.partner e hs i := by
  have hc : (shape s).reverse = shape s := RowOrbits.symmetric (by
    rw [show (shape s).cuts = s from BlockShape.cuts_cutEquiv_symm s]
    exact hs)
  apply e.injective
  apply weylDoubleCoset_injective
  rw [L.partner_coset e hs i,← hi,← hj]
  exact (x.transport_iff y L.coordinates Fin.revPerm σ Fin.revPerm L.coordinates_block
    (RowOrbits.block_rev hc)).mpr (h.reflects ρ hinj he)

end ColumnOrbits

namespace GLComplex.Columns
open SupportExchange
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {Y : GLComplex.{u,v} D n} (L : Y.Columns) {τ : Equiv.Perm (Fin L.shape.length)}
    (pairs : ColumnOrbits L.shape τ P)

/-- A symmetric coarse flag space with the required control of evaluations. -/
def HasCoarseKernel : Prop :=
  ∃ M : BlockShape n, M.reverse = M ∧ L.shape.parabolic E.Carrier ≤ M.parabolic E.Carrier ∧
    pairs.Isolates M ∧ (letI := D.topology
      ∀ x, (∀ a ∈ M.parabolic E.Carrier, L.value x a = 0) → L.value (Y.T x) 1 = 0)

/-- A nonzero overlap forces the two row multisets to match after twisting. -/
def RowComparison (τ : Equiv.Perm (Fin L.shape.length)) : Prop :=
  ∀ {s : Cuts n} (hs : reflect s = s)
    (O : SupportOrder D L.shape (Aubert.ActualCutComplex.shape s)) (i j : Fin O.length)
    (x y : RowAssignment L.shape (Aubert.ActualCutComplex.shape s)),
    x.cell.val = O.index i → y.cell.val = O.index j →
    ¬ VanishingOverlap (L.support O) (Y.stableValue hs) i j →
    ∀ k, x.content L.ρ k = y.content (L.ρ ∘ τ) k.rev

set_option maxHeartbeats 1400000 in
/-- The two tests for overlap suffice for the actual support filtration. -/
theorem exchange_of_coarse {K : Type w} [Field K] [Algebra K E.Carrier]
    (c : E.Carrier ≃ₐ[K] E.Carrier) (hc : c * c = 1) (hn : 0 < n)
    (hp : letI := D.topology; Y.θ.toMulEquiv = glTwist c n hc) (hsq : Function.Involutive Y.T)
    (hinj : Function.Injective (fun a => L.ρ (pairs.index (.inr a))))
    (hM : L.HasCoarseKernel pairs) (hr : L.RowComparison τ)
    {s : Cuts n} (hs : reflect s = s)
    (O : SupportOrder D L.shape (Aubert.ActualCutComplex.shape s)) :
    SupportExchange (L.support O) (Y.stableValue hs) (pairs.partner O.index hs) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  obtain ⟨M,hm,hle,hiso,hk⟩ := hM
  have hθ : ∀ g ∈ M.parabolic E.Carrier, Y.θ g ∈ M.parabolic E.Carrier := by
    intro g hg
    rw [show Y.θ g = glTwist c n hc g from DFunLike.congr_fun hp g]
    have he := TwistedGL.glTwist_map_parabolic c hc M
    rw [hm] at he
    exact he ▸ (show glTwist c n hc g ∈ (M.parabolic E.Carrier).map
      (glTwist c n hc).toMonoidHom from ⟨g,hg,rfl⟩)
  have hC : (Aubert.ActualCutComplex.shape s).reverse = Aubert.ActualCutComplex.shape s :=
    RowOrbits.symmetric (by
      rw [show (Aubert.ActualCutComplex.shape s).cuts = s from BlockShape.cuts_cutEquiv_symm s]
      exact hs)
  apply L.exchange_of_overlap O hs hsq (pairs.partner_twice O.index hs) hn
  intro i j hne hi hj
  obtain ⟨x,hx⟩ := RowAssignment.cell_bijective.surjective ⟨O.index i,hi⟩
  obtain ⟨y,hy⟩ := RowAssignment.cell_bijective.surjective ⟨O.index j,hj⟩
  have hx' : x.cell.val = O.index i := congrArg Subtype.val hx
  have hy' : y.cell.val = O.index j := congrArg Subtype.val hy
  by_contra hv
  apply hv
  apply L.overlap_of_coarse O hs hsq i j (M.parabolic E.Carrier)
    (M.isClosed_parabolic E.Carrier) hle hθ hk
  intro a b ha hb he
  rw [O.minimal,← hx'] at ha
  rw [O.minimal,← hy'] at hb
  rw [show Y.θ a = glTwist c n hc a from DFunLike.congr_fun hp a] at he
  have hal := hiso.aligned_of_intersection c hc hm hC hle x y a b ha hb he
  exact hne (hal.partner_of_content O.index hs i j hx' hy' L.ρ hinj (hr hs O i j x y hx' hy' hv))

end GLComplex.Columns
end Langlands.Endoscopy.TwistedAubert
