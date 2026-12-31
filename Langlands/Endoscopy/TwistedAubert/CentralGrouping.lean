import Langlands.Endoscopy.TwistedAubert.FixedPrecedence
import Langlands.Endoscopy.TwistedAubert.RowProducts

/-! # Pinned equivalence after grouping the central cuspidal factors -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric PadicField.TopologicalData
open Langlands.Classification.SegmentProductCuspidalEmbedding
universe u v w
variable {n r : ℕ} {B M : BlockShape n} {P : PairSizes n r}

namespace ColumnOrbits
variable {σ : Equiv.Perm (Fin B.length)} {pairs : ColumnOrbits B σ P}
    {R : RowRefinement B M}

theorem Isolates.fixed_of_distinct (h : pairs.Isolates M) (hM : M.reverse = M)
    (hR : R.Ordered) {i j : Fin B.length} (hne : i ≠ j) (he : R.row i = R.row j) :
    σ i = i := by
  obtain ⟨(⟨k,b⟩|k),hi⟩ := pairs.index.surjective i
  · let a := B.index i ⟨0,B.positive i⟩
    let a' := B.index j ⟨0,B.positive j⟩
    have ha : blockIndex B a = i := blockIndex_index _ _ _
    have ha' : blockIndex B a' = j := blockIndex_index _ _ _
    have hm : blockIndex M a' = blockIndex M a := by
      rw [← hR.row_block,← hR.row_block,ha,ha',he]
    exact (hne (ha'.symm.trans ((h.same hM k b a a' (ha.trans hi.symm) hm).trans hi)).symm).elim
  · rw [← hi,pairs.fixed]

theorem reflected_word_sum (h : ∀ j, R.row (σ j) = (R.row j).rev)
    {α : Type*} [AddCommMonoid α] (ρ : Fin B.length → α) (i : Fin M.length) :
    ∑ k : Fin (R.inner i.rev).length, ρ (σ (R.word i.rev k.rev)) = ∑ k, ρ (R.word i k) := by
  refine (Equiv.sum_comp (Fin.revPerm (n := (R.inner i.rev).length))
    (fun k => ρ (σ (R.word i.rev k)))).trans ?_
  change ∑ k, (ρ ∘ σ) (R.word i.rev k) = _
  rw [R.word_sum (ρ ∘ σ) i.rev, R.word_sum ρ i]
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi : R.row j = i.rev ↔ (R.row j).rev = i := by
    rw [← Fin.rev_injective.eq_iff, Fin.rev_rev]
  simp only [h, hi, Function.comp_apply]

end ColumnOrbits

namespace GLComplex.Columns
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {a b m l : ℕ}
local notation "D" => E.canonicalTopologicalData
local instance groupedTopology : TopologicalSpace E.Carrier := (D).topology
local instance groupedTopRing : IsTopologicalRing E.Carrier :=
  NormalizedIntertwining.isTopologicalRing (D)
variable {Y : GLComplex.{u,v} E.canonicalTopologicalData n} (L : Y.Columns)

/-- Precedence order on the singleton segments attached to a list of column indices. -/
def WordOrdered (f : Fin m → Fin L.k) : Prop :=
  (D).IsPrecedenceOrdered (fun k => (D).singletonSegment (L.ρ (f k)))

set_option maxHeartbeats 1400000 in
theorem word_related {f : Fin m → Fin L.k} {g : Fin l → Fin L.k}
    {U : SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier)}
    {V : SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier)} (he : a = b)
    (hu : L.IsWord U f) (hv : L.IsWord V g) (hf : L.WordOrdered f) (hg : L.WordOrdered g)
    (hm : ∀ ρ : Fin L.k → (D).Multisegment.{max u v,u}, ∑ k, ρ (f k) = ∑ k, ρ (g k)) :
    ZeroParameter.Related (E := E) he U V := by
  subst b
  obtain ⟨sf,⟨e⟩⟩ := hu
  obtain ⟨sg,⟨e'⟩⟩ := hv
  let d := SegmentProductDatum.ofCuspidals (D) (L.ρ ∘ f) sf (fun k => L.A (f k))
  let d' := SegmentProductDatum.ofCuspidals (D) (L.ρ ∘ g) sg (fun k => L.A (g k))
  have heq : d.multisegment = d'.multisegment := by
    rw [SegmentProductDatum.multisegment,SegmentProductDatum.multisegment,
      ofFn_multiset_eq_sum,ofFn_multiset_eq_sum]
    exact hm (fun k => {(D).singletonSegment (L.ρ k)})
  obtain ⟨i⟩ := Langlands.Classification.orderedSegmentSocleProductIndependence.{u,v} E (D)
    d d' hf hg
    (SegmentProductDatum.ofCuspidals_hasSegmentSocles (D) _ sf _ (fun k => L.represents (f k)))
    (SegmentProductDatum.ofCuspidals_hasSegmentSocles (D) _ sg _ (fun k => L.represents (g k))) heq
  exact ⟨(e.trans (SmoothRep.equivOfIso i)).trans e'.symm⟩

variable {σ : Equiv.Perm (Fin L.shape.length)} (pairs : ColumnOrbits L.shape σ P)
    {R : RowRefinement L.shape M} {K : Type w} [Field K] [Algebra K E.Carrier]
    (c : E.Carrier ≃ₐ[K] E.Carrier) (hc : c * c = 1) (hcont : Continuous c)

include hcont in
theorem ordered_of_single_row (hp : L.PairedBy c hc σ) (hi : pairs.Isolates M)
    (hM : M.reverse = M) (hR : R.Ordered) (f : Fin m → Fin L.k)
    (hf : Function.Injective f) (i : Fin M.length) (h : ∀ k, R.row (f k) = i) :
    L.WordOrdered f := by
  intro j k hjk
  have hne := hf.ne hjk.ne
  have he := (h j).trans (h k).symm
  exact hp.fixed_not_precedes c hc hcont (hi.fixed_of_distinct hM hR hne he)
    (hi.fixed_of_distinct hM hR hne.symm he.symm)

set_option maxHeartbeats 1600000 in
theorem grouped_pairing (hp : L.PairedBy c hc σ) (hi : pairs.Isolates M)
    (hM : M.reverse = M) (hR : R.Ordered) (h : ∀ j, R.row (σ j) = (R.row j).rev) :
    L.GroupedPairing R c hc hcont := by
  intro i
  have e := RowOrbits.size_rev hM i
  refine ⟨e,L.word_related e (L.pulled_row_word c hc hcont R hp i.rev)
    (L.row_word R i) ?_ ?_ (fun ρ => ColumnOrbits.reflected_word_sum h ρ i)⟩
  · apply L.ordered_of_single_row pairs c hc hcont hp hi hM hR _
      (σ.injective.comp ((R.word_injective i.rev).comp Fin.rev_injective)) i
    intro k
    simp only [Function.comp_apply,h,RowRefinement.word,R.row_index,Fin.rev_rev]
  · exact L.ordered_of_single_row pairs c hc hcont hp hi hM hR _ (R.word_injective i) i
      (R.row_index i)

include hcont in
theorem coarse_kernel (hn : 0 < n) (hp : Y.θ.toMulEquiv = glTwist c n hc)
    (ho : pairs.OutsideIn) (ht : 0 < pairs.t) (h : L.PairedBy c hc σ) :
    L.HasCoarseKernel pairs := by
  obtain ⟨M,hM,hc',hi,R,hR,hr⟩ := pairs.grouped ho ht
  exact ⟨M,hM,RowRefinement.parabolic_le E.Carrier hc',hi,
    L.kernel_of_grouped R c hc hcont hR hM
      (L.grouped_pairing pairs c hc hcont h hi hM hR hr) hn hp⟩

end GLComplex.Columns
end Langlands.Endoscopy.TwistedAubert
