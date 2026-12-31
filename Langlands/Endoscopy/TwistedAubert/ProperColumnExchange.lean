import Langlands.Endoscopy.TwistedAubert.CentralGrouping
import Langlands.Endoscopy.TwistedAubert.OverlapConstituents
import Langlands.Endoscopy.TwistedAubert.ReflectedSlot

/-! # Support exchange for ordered columns with distinct fixed factors -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear RowRestriction SupportExchange
universe u v w
variable {n r : ℕ} {B C : BlockShape n}

theorem RowAssignment.content_of_refinement (x : RowAssignment B C) (R : RowRefinement B C)
    (h : R.row = x.val) {α : Type*} (ρ : Fin B.length → α) (k : Fin C.length) :
    x.content ρ k = ∑ j, ({ρ (R.word k j)} : Multiset α) := by
  rw [RowAssignment.content,← h]
  exact (R.word_sum (fun i => ({ρ i} : Multiset α)) k).symm

namespace GLComplex.Columns
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
local notation "D" => E.canonicalTopologicalData
local instance exchangeTopology : TopologicalSpace E.Carrier := (D).topology
local instance exchangeTopRing : IsTopologicalRing E.Carrier :=
  NormalizedIntertwining.isTopologicalRing (D)
variable {Y : GLComplex.{u,v} E.canonicalTopologicalData n} (L : Y.Columns) {P : PairSizes n r}
    {σ : Equiv.Perm (Fin L.shape.length)} (pairs : ColumnOrbits L.shape σ P)
    {K : Type w} [Field K] [Algebra K E.Carrier]
    (c : E.Carrier ≃ₐ[K] E.Carrier) (hc : c * c = 1) (hcont : Continuous c)

/-- A common irreducible subquotient of one row induction and the pinned pullback
of the opposite row induction in a second refinement. -/
def CommonRowFactor (R S : RowRefinement L.shape C) (he : C.reverse = C) (k : Fin C.length) :
    Prop :=
  ∃ X : SmoothRep.{0,u,max u v} ℂ (GeneralLinear (C.size k) E.Carrier), X.IsIrreducible ∧
    SmoothRep.IsSubquotient X (L.groupedBlocks R k) ∧
    SmoothRep.IsSubquotient X
      (SmoothRep.pullback (opposite c hc hcont he k) (L.groupedBlocks S k.rev))

set_option maxHeartbeats 1600000 in
theorem content_eq_of_common_factor (h : L.PairedBy c hc σ)
    (x y : RowAssignment L.shape C) (R S : RowRefinement L.shape C)
    (hx : R.row = x.val) (hy : S.row = y.val) (he : C.reverse = C) (k : Fin C.length)
    (hf : L.CommonRowFactor c hc hcont R S he k) :
    x.content L.ρ k = y.content (L.ρ ∘ σ) k.rev := by
  obtain ⟨X,hi,hr,hs⟩ := hf
  have h₁ := (L.row_word R k).support_eq hi hr
  have h₂ := ((L.pulled_row_word c hc hcont S h k.rev).change_rank
    (RowOrbits.size_rev he k).symm).support_eq hi hs
  refine (x.content_of_refinement R hx L.ρ k).trans (h₁.symm.trans (h₂.trans ?_))
  refine Eq.trans ?_ (y.content_of_refinement S hy (L.ρ ∘ σ) k.rev).symm
  exact Equiv.sum_comp (Fin.revPerm (n := (S.inner k.rev).length))
    (fun j => ({L.ρ (σ (S.word k.rev j))} : Multiset (D).CuspidalDatum.{max u v,u}))

set_option maxHeartbeats 2400000 in
include hcont in
theorem row_comparison (hn : 0 < n) (hp : Y.θ.toMulEquiv = glTwist c n hc)
    (h : L.PairedBy c hc σ) : L.RowComparison σ := by
  intro s hs O i j x y hx hy hv k
  let C := Aubert.ActualCutComplex.shape s
  have he : C.reverse = C := RowOrbits.symmetric (by
    rw [show C.cuts = s from BlockShape.cuts_cutEquiv_symm s]
    exact hs)
  obtain ⟨R,hR,⟨u⟩⟩ := L.whole_grade_tensor hn O i x hx
  obtain ⟨S,hS,⟨v⟩⟩ := L.whole_grade_tensor hn O j y hy
  let θ := opposite c hc hcont he k
  let a := slot E C k
  let b := (slot E C k.rev).comp θ.toMonoidHom
  have ha : Continuous a := slot_continuous E C k
  have hb : Continuous b := (slot_continuous E C k.rev).comp θ.continuous
  have hY : IsSmooth (Y.leviRep s).ρ := ((D).normalizedJacquetFunctor C |>.obj Y.A).isSmooth
  have hi := isSmooth_comp a ha (L.smooth_of_rows R (Z := (L.support O).gradedRepresentation i) u)
  have hj := isSmooth_comp b hb (L.smooth_of_rows S (Z := (L.support O).gradedRepresentation j) v)
  by_contra hne
  apply hv
  refine VanishingOverlap.of_separated a b (isSmooth_comp a ha hY)
    (Y.stable_slot c hc hcont hp hs he k) hi hj ?_
  intro X hX h₁ h₂
  have hr := L.restricted_row R (Z := (L.support O).gradedRepresentation i) u k
    (ContinuousMulEquiv.refl _) (X := X) hX (SmoothRep.isSubquotient_iff_representation.mp h₁)
  have ht := L.restricted_row S (Z := (L.support O).gradedRepresentation j) v k.rev
    θ (X := X) hX (SmoothRep.isSubquotient_iff_representation.mp h₂)
  exact hne (L.content_eq_of_common_factor c hc hcont h x y R S hR hS he k ⟨X,hX,hr,ht⟩)

set_option maxHeartbeats 1200000 in
include hcont in
/-- The Whittaker-normalized operator exchanges the actual support grades on
proper stable cuts, including when several distinct columns are fixed. -/
theorem properExchange_of_outsideIn (hn : 0 < n) (hp : Y.θ.toMulEquiv = glTwist c n hc)
    {N : Subgroup (GeneralLinear n E.Carrier)} {χ : N →* ℂˣ} (hw : Y.FixesFunctional N χ)
    (ho : pairs.OutsideIn) (h : L.PairedBy c hc σ)
    (hinj : Function.Injective (fun a => L.ρ (pairs.index (.inr a)))) :
    L.ProperExchange pairs := by
  by_cases ht : pairs.t ≤ 1
  · exact L.properExchange_of_paired pairs c hc hcont hn hp hw ho ht h
  have hM := L.coarse_kernel pairs c hc hcont hn hp ho (by omega) h
  have hr : L.RowComparison σ := L.row_comparison c hc hcont hn hp h
  intro s _ hs
  obtain ⟨O⟩ := SupportOrder.exists_order D L.shape (Aubert.ActualCutComplex.shape s) hn
  exact ⟨O,L.exchange_of_coarse pairs c hc hn hp (L.pinned_square c hc hn hp hw)
    hinj hM hr hs O⟩

end GLComplex.Columns
end Langlands.Endoscopy.TwistedAubert
