import Langlands.Endoscopy.CoTempered.RectangleSpanning
import Langlands.Representation.Classification.SegmentHeadProductCuspidalQuotient

/-! # Ordered segment heads on a rectangular array of cuspidal twists -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators.RectangleWords

open _root_.CategoryTheory GeneralLinear Langlands.Classification PadicField.TopologicalData
  Langlands.Classification.SegmentProductCuspidalEmbedding TwistedAubert

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
  (ρ : T.CuspidalDatum.{max u v,u}) {m d : ℕ} (x : Fin m → ℕ)

/-- The cuspidal word of integral twists of a common datum. -/
def word : CuspidalWord.{u,v} T (m * ρ.rank) m where
  label i := ρ.twist (x i : ℝ)
  total := by
    change (∑ _ : Fin m, ρ.rank) = m * ρ.rank
    simp

set_option maxHeartbeats 1000000 in
theorem word_iso_product :
    letI := T.topology
    Nonempty ((word ρ x).induced ≅ product T ρ.rank_pos ρ.representative x) := by
  let := T.topology
  let A := fun i => segmentSupercuspidalFactor F T ρ.representative (x i : ℝ)
  have hA (i : Fin m) : ((word ρ x).label i).IsRepresentedBy (A i) := by
    exact congrArg (T.supercuspidalClassRealPowerTwist ρ.rank (x i : ℝ))
      ρ.isRepresentedBy_representative
  have e := T.cuspidalProductInducedIsoOfRepresented (ρ := (word ρ x).label)
    (A' := A) (word ρ x).total
    (fun i => ((word ρ x).label i).isRepresentedBy_representative) hA
  exact ⟨e⟩

/-- Reverse the two long rows, then commute nonadjacent factors to obtain
the product for the short rows. -/
theorem word_reverse_rows_iso_columns (a : ℕ) :
    letI := T.topology
    Nonempty ((word ρ (rows (a := a))).reverse.induced ≅
      (word ρ (columns (a := a))).induced) := by
  let := T.topology
  obtain ⟨e⟩ := word_iso_product ρ (fun i : Fin (a + a) => rows i.rev)
  obtain ⟨f⟩ := word_iso_product ρ (columns (a := a))
  obtain ⟨g⟩ := reverse_rows_iso_columns T ρ.rank_pos ρ.representative a
  exact ⟨e ≪≫ g ≪≫ f.symm⟩

theorem spanning_precomp {G : Type u} [Group G] [TopologicalSpace G]
    {U V P : SmoothRep.{0,u,v} ℂ G} (e : U ≅ V) (h : SpanningQuotient V P) :
    SpanningQuotient U P := by
  obtain ⟨q, hq, hs⟩ := h
  let a := SmoothRep.equivOfIso e
  refine ⟨q.comp a.toIntertwiningMap, hq.comp a.toLinearEquiv.surjective, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hs (f.comp a.symm.toIntertwiningMap)
  refine ⟨c, ?_⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  have hy := congrArg (fun g => g (a y)) hc
  change f (a.symm (a y)) = c • q (a y) at hy
  rw [Representation.Equiv.symm_apply_apply] at hy
  exact hy

private theorem induced_iso_of_list_eq {k : ℕ} (δ : Fin k → T.CuspidalDatum.{max u v,u})
    (h : ∑ i, (δ i).rank = m * ρ.rank)
    (R : letI := T.topology
      ∀ i, SupercuspidalRep.{u,max u v} (F := F.Carrier) (n := (δ i).rank))
    (hR : ∀ i, (δ i).IsRepresentedBy (R i))
    (hδ : List.ofFn δ = List.ofFn (word ρ x).label) :
    letI := T.topology
    Nonempty ((word ρ x).induced ≅ T.cuspidalProductInduced δ h R) := by
  let := T.topology
  have hkm : k = m := by simpa using congrArg List.length hδ
  subst k
  have he := List.ofFn_injective hδ
  subst δ
  exact ⟨T.cuspidalProductInducedIsoOfRepresented h
    (fun i => ((word ρ x).label i).isRepresentedBy_representative) hR⟩

/-- In a reversed concatenation of increasing rows, the largest entry of
row `j` cannot occur before position `d*j`. -/
theorem first_position {b : ℕ} (hlen : b * d = m)
    (hx : ∀ (j : Fin b) (i : Fin d) (k : Fin m),
      k.val = i.val + d * j.val → x k = j.rev.val + i.val)
    (j : Fin b) (k : Fin m) (hk : x k.rev + 1 = j.val + d) :
    d * j.val ≤ k.val := by
  let e : Fin b × Fin d ≃ Fin m := finProdFinEquiv.trans (finCongr hlen)
  obtain ⟨⟨t, i⟩, he⟩ := e.surjective k.rev
  have hp : k.rev.val = i.val + d * t.val :=
    (congrArg Fin.val he).symm
  have hxt := hx t i k.rev hp
  have hj : j.val ≤ t.rev.val := by omega
  have hs : d * (t.rev.val + 1 + t.val) = m := by
    rw [show t.rev.val + 1 + t.val = b by rw [Fin.val_rev]; omega, Nat.mul_comm, hlen]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hs
  rw [Fin.val_rev] at hp
  exact (Nat.mul_le_mul_left d hj).trans (by omega)

variable (D : T.SegmentProductDatum.{max u v,u} (m * ρ.rank))
  (hbase : ∀ j, (D.segments j).base = ρ.twist (j.rev.val : ℝ))
  (hs : ∀ j, (D.segments j).length = d)
  (hlen : D.length * d = m)
  (hx : ∀ (j : Fin D.length) (i : Fin d) (k : Fin m),
    k.val = i.val + d * j.val → x k = j.rev.val + i.val)

include hbase hs hlen hx in
/-- Reading the segment members in order gives precisely the indicated list. -/
theorem ordered_members :
    List.ofFn (memberFamily D) = List.ofFn (word ρ x).label := by
  let S := memberRefinement D
  have hS (j : Fin D.shape.length) : (S j).length = d := hs j
  have hel : (D.shape.flatten S).length = m := by
    change ∑ j, (S j).length = m
    simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hlen
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hel
  intro k h₁ h₂
  simp only [List.getElem_ofFn]
  let e := D.shape.flattenBlockEquiv S
  let q := e.symm ⟨k, by simpa using h₁⟩
  have hpos : k = q.2.val + d * q.1.val := by
    have he : (e q).val = k := congrArg Fin.val (e.apply_symm_apply _)
    have h := finSigmaFinEquiv_apply (n := fun j => (S j).length) q
    change (e q).val = (∑ a : Fin q.1.val, (S (Fin.castLE q.1.isLt.le a)).length) +
      q.2.val at h
    rw [← he, h]
    simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Nat.mul_comm, Nat.add_comm]
  have ht : x ⟨k, by simpa using h₂⟩ = q.1.rev.val + q.2.val :=
    hx q.1 (q.2.cast (hS q.1)) _ hpos
  change (D.segments q.1).base.twist (q.2.val : ℝ) = ρ.twist (x ⟨k, _⟩ : ℝ)
  erw [hbase q.1, CuspidalDatum.twist_twist, ht, Nat.cast_add, add_comm]
  rfl

include hbase hs hlen hx in
set_option maxHeartbeats 1200000 in
/-- Flattening the supplied heads gives the indicated cuspidal content and
an actual quotient map from the product of the prescribed twists. -/
theorem ordered_quotient (hh : D.HasSegmentHeads) :
    letI := T.topology
    (List.ofFn (word ρ x).label : Multiset _) = D.multisegment.cuspidalContent ∧
      ∃ q : (product T ρ.rank_pos ρ.representative x).representation.IntertwiningMap
        D.induced.representation, Function.Surjective q := by
  let := T.topology
  let C := segmentHeadProductCuspidalQuotient T D hh
  have hm : List.ofFn C.members = List.ofFn (word ρ x).label :=
    ordered_members ρ x D hbase hs hlen hx
  obtain ⟨e⟩ := induced_iso_of_list_eq ρ x C.members C.rank_sum C.representatives C.represents hm
  obtain ⟨i⟩ := word_iso_product ρ x
  exact ⟨by rw [← hm]; exact C.content_eq,
    (SmoothRep.hom C.quotientMap).comp (SmoothRep.hom (i.symm ≪≫ e).hom),
    C.surjective.comp (SmoothRep.hom_hom_surjective (i.symm ≪≫ e))⟩

include hbase hs hlen hx in
set_option maxHeartbeats 1600000 in
/-- The cuspidal word maps onto the ordered product and every further
quotient, spanning the space of intertwiners in each case. -/
theorem ordered_spanning (hd : 0 < d) (hm : 0 < m) (hh : D.HasSegmentHeads) :
    letI := T.topology
    (List.ofFn (word ρ x).label : Multiset _) = D.multisegment.cuspidalContent ∧
    SpanningQuotient (word ρ x).induced D.induced ∧
    ∀ Y : SmoothRep.{0,u,max u v} ℂ (GeneralLinear (m * ρ.rank) F.Carrier),
      ∀ g : D.induced.representation.IntertwiningMap Y.representation,
        Function.Surjective g → SpanningQuotient (word ρ x).induced Y := by
  let := T.topology
  obtain ⟨hc, q, hq⟩ := ordered_quotient ρ x D hbase hs hlen hx hh
  have hB (j : Fin D.shape.length) : D.shape.size j = d * ρ.rank := by
    change (D.segments j).length * (D.segments j).base.rank = _
    erw [hs j, hbase j]
    rfl
  have hu := upper_count T ρ.representative ρ.isRepresentedBy_representative
    D hbase hh hd hm hlen hB (fun i => x i.rev) (first_position x hlen hx)
  obtain ⟨e⟩ := word_iso_product ρ x
  refine ⟨hc, spanning_precomp e ?_, fun Y g hg => spanning_precomp e ?_⟩
  · exact spanning_of_upper_count T ρ.rank_pos ρ.representative x hm D.induced q hq hu
  · exact spanning_of_quotient T ρ.rank_pos ρ.representative x hm Y D.induced (g.comp q)
      (hg.comp hq) g hg hu

end Langlands.Endoscopy.CoTempered.MixedOperators.RectangleWords
