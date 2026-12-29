import Langlands.Stabilization.Descent.ParameterLocalization

/-! # Finite regrouping of the parameter coefficients -/

noncomputable section

open scoped Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global StableCorrespondence Endoscopy.Weighted.OrbitalGerm

universe u

namespace SumsOn

variable {α β ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {s : Set α} {d e : α → M} {v w : M}

theorem of_finset (t : Finset α) (h : s ∩ Function.support d ⊆ ↑t)
    (ht : ↑t ⊆ s) (he : ∑ a ∈ t, d a = v) : SumsOn s d v :=
  ⟨t.finite_toSet.subset h, (finsum_mem_eq_sum_of_subset d h ht).trans he⟩

theorem sum_eq (hd : SumsOn s d v) (t : Finset α)
    (h : s ∩ Function.support d ⊆ ↑t) (ht : ↑t ⊆ s) : ∑ a ∈ t, d a = v :=
  (finsum_mem_eq_sum_of_subset d h ht).symm.trans hd.2

theorem restrict_sum (hd : SumsOn s d v) : ∑ a ∈ hd.1.toFinset, d a = v :=
  (finsum_mem_eq_sum d hd.1).symm.trans hd.2

theorem map [Module ℂ M] [Module ℂ N] (hd : SumsOn s d v) (L : M →ₗ[ℂ] N) :
    SumsOn s (fun x => L (d x)) (L v) := by
  refine of_finset hd.1.toFinset ?_ ?_ ?_
  · intro a ha
    exact hd.1.mem_toFinset.mpr ⟨ha.1, fun h => ha.2 (by simp [h])⟩
  · exact fun _ ha => (hd.1.mem_toFinset.mp ha).1
  · rw [← map_sum, hd.restrict_sum]

theorem sub (hd : SumsOn s d v) (he : SumsOn s e w) :
    SumsOn s (d - e) (v - w) := by
  let t := hd.1.toFinset ∪ he.1.toFinset
  have ht : ↑t ⊆ s := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (hd.1.mem_toFinset.mp ha).1
    · exact (he.1.mem_toFinset.mp ha).1
  refine of_finset t ?_ ht ?_
  · intro a ha
    by_cases h : d a = 0
    · exact Finset.mem_union_right _ (he.1.mem_toFinset.mpr
        ⟨ha.1, fun he' => ha.2 (by simp [h, he'])⟩)
    · exact Finset.mem_union_left _ (hd.1.mem_toFinset.mpr ⟨ha.1, h⟩)
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    rw [hd.sum_eq t (fun _ h => Finset.mem_union_left _ (hd.1.mem_toFinset.mpr h)) ht,
      he.sum_eq t (fun _ h => Finset.mem_union_right _ (he.1.mem_toFinset.mpr h)) ht]

theorem total [Fintype ι] {d : ι → α → M} {v : ι → M} (h : ∀ i, SumsOn s (d i) (v i)) :
    SumsOn s (fun x => ∑ i, d i x) (∑ i, v i) := by
  let t := Finset.univ.biUnion (fun i => (h i).1.toFinset)
  have ht : ↑t ⊆ s := by
    intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    exact ((h i).1.mem_toFinset.mp hi).1
  refine of_finset t ?_ ht ?_
  · intro a ha
    by_contra hn
    exact ha.2 (Finset.sum_eq_zero fun i hi => by
      by_contra hne
      exact hn (Finset.mem_biUnion.mpr ⟨i, hi, (h i).1.mem_toFinset.mpr ⟨ha.1, hne⟩⟩))
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => (h i).sum_eq t (fun _ ha =>
      Finset.mem_biUnion.mpr ⟨i, hi, (h i).1.mem_toFinset.mpr ha⟩) ht

/-- Assemble a finite disjoint family of fibres. -/
theorem partition [Fintype ι] (f : α → β) (g : ι → β) (hg : Function.Injective g)
    (hs : ∀ a, a ∈ s ↔ ∃ i, f a = g i) {v : ι → M}
    (h : ∀ i, SumsOn {a | f a = g i} d (v i)) : SumsOn s d (∑ i, v i) := by
  let t := fun i => (h i).1.toFinset
  refine of_finset (Finset.univ.biUnion t) ?_ ?_ ?_
  · intro a ha
    obtain ⟨i, hi⟩ := (hs a).mp ha.1
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (h i).1.mem_toFinset.mpr ⟨hi, ha.2⟩⟩
  · intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    exact (hs a).mpr ⟨i, ((h i).1.mem_toFinset.mp hi).1⟩
  · have disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) t := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro a ha hb
      have hi : f a = g i := ((h i).1.mem_toFinset.mp ha).1
      have hj : f a = g j := ((h j).1.mem_toFinset.mp hb).1
      exact hij (hg (hi.symm.trans hj))
    rw [Finset.sum_biUnion disj]
    exact Finset.sum_congr rfl fun i _ => (h i).restrict_sum

/-- Regroup over a possibly infinite set of labels using the image of the support. -/
theorem push (f : α → β) {b : Set β} (hd : SumsOn (f ⁻¹' b) d v) :
    SumsOn b (fun y => ∑ᶠ x ∈ {x | f x = y}, d x) v := by
  let t := hd.1.toFinset
  refine of_finset (t.image f) ?_ ?_ ?_
  · intro y hy
    obtain ⟨a, ha, hne⟩ := exists_ne_zero_of_finsum_mem_ne_zero hy.2
    change f a = y at ha
    exact Finset.mem_image.mpr ⟨a, hd.1.mem_toFinset.mpr ⟨show f a ∈ b by
      rw [ha]; exact hy.1, hne⟩, ha⟩
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact (hd.1.mem_toFinset.mp ha).1
  · refine Eq.trans ?_ ((Finset.sum_fiberwise_of_maps_to
      (s := t) (t := t.image f) (g := f) (fun _ => Finset.mem_image_of_mem f) d).trans
      hd.restrict_sum)
    refine Finset.sum_congr rfl fun y hy => finsum_mem_eq_sum_of_subset d ?_ ?_
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have eq : f a = f z := ha.1
      exact Finset.mem_filter.mpr ⟨hd.1.mem_toFinset.mpr ⟨show f a ∈ b by
        rw [eq]; exact (hd.1.mem_toFinset.mp hz).1, ha.2⟩, eq⟩
    · exact fun _ ha => (Finset.mem_filter.mp ha).2

end SumsOn

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace Input.Parameters

variable {A : Input F V} (P : A.Parameters)

theorem chiV_injective : Function.Injective P.chiV := by
  intro O Q h
  exact funext fun v => (P.localChi v).injective (congrFun h v)

theorem invariant_sums (hr : P.RationalLocalization) (O : A.Class) :
    SumsOn (P.fibre O) P.invariant (A.invariant O) := by
  let := (A.finite O).fintype
  let g : ↥(rationalClasses O) → A.LocalClass :=
    fun c => ⟨c.val, Set.image_subset_range _ _ c.property⟩
  have hg : Function.Injective g :=
    fun _ _ h => Subtype.ext (congrArg (fun c : A.LocalClass => c.val) h)
  apply SumsOn.push P.label
  refine SumsOn.partition P.atV g hg ?_ (fun c => hr.1 (g c))
  intro C
  rw [Set.mem_preimage, ← hr.2]
  constructor
  · exact fun h => ⟨⟨(P.atV C).val, h⟩, rfl⟩
  · rintro ⟨c, hc⟩
    rw [hc]
    exact c.property

end Input.Parameters

namespace System.Parameters

variable {S : System.{u} F V} {P : S.Parameters}

private theorem sum_subset {α M : Type*} [AddCommMonoid M] {s t : Set α}
    [Fintype ↥s] [Fintype ↥t] (d : α → M) (h : s ⊆ t)
    (hz : ∀ x ∈ t, x ∉ s → d x = 0) : (∑ x : ↥t, d x.val) = ∑ x : ↥s, d x.val := by
  rw [← Finset.sum_subtype t.toFinset (fun x => Set.mem_toFinset),
    ← Finset.sum_subtype s.toFinset (fun x => Set.mem_toFinset)]
  exact (Finset.sum_subset (fun _ hx => Set.mem_toFinset.mpr (h (Set.mem_toFinset.mp hx)))
    (fun x hx hn => hz x (Set.mem_toFinset.mp hx) (fun hx' => hn (Set.mem_toFinset.mpr hx')))).symm

private theorem lower_sums (he : P.EndoscopicLocalization) (i : S.I) (j : (S.family i).J)
    (ih : ∀ Q, SumsOn ((P.data (S.child i j).val).fibre Q) (P.SA (S.child i j))
      (S.SA (S.child i j) Q)) (O : (S.input i).Class) :
    letI := ((he.2 i j).2.1 O).fintype
    SumsOn ((P.norm i j).onStab ⁻¹' (P.data i).fibre O) (P.SA (S.child i j))
      (∑ Q : ↥(P.localFibre i j O), S.SA (S.child i j) Q.val) := by
  let := ((he.2 i j).2.1 O).fintype
  let B := P.data (S.child i j).val
  let g := fun Q : ↥(P.localFibre i j O) => B.chiV Q.val
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (B.chiV_injective h)
  refine SumsOn.partition B.loc g hg ?_ (fun Q => ih Q.val)
  intro y
  change (P.data i).loc ((P.norm i j).onStab y) = (P.data i).chiV O ↔ _
  rw [(he.2 i j).1]
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := he.1 (S.child i j) (B.loc y)
    exact ⟨⟨Q, (congrArg (P.normV i j) hQ).trans h⟩, hQ.symm⟩
  · rintro ⟨Q, hQ⟩
    exact (congrArg (P.normV i j) hQ).trans Q.property

private theorem term_sums (he : P.EndoscopicLocalization) (i : S.I) (j : (S.family i).J)
    (ih : ∀ Q, SumsOn ((P.data (S.child i j).val).fibre Q) (P.SA (S.child i j))
      (S.SA (S.child i j) Q)) (O : (S.input i).Class) :
    SumsOn ((P.data i).fibre O) (P.term i j (P.SA (S.child i j)))
      (((S.family i).term j).contribution (S.input (S.child i j).val).lift
        (S.SA (S.child i j)) O) := by
  let e := (S.family i).term j
  let := ((he.2 i j).2.1 O).fintype
  have h := ((lower_sums he i j ih O).push (P.norm i j).onStab).map e.weightedMap
  have hs := (he.2 i j).2.2.1
  have hz : ∀ Q ∈ P.localFibre i j O, Q ∉ endoscopicClasses e.charts O →
      e.weightedMap (S.SA (S.child i j) Q) = 0 := by
    intro Q hQ hn
    apply (he.2 i j).2.2.2 Q
    rintro ⟨R, hR⟩
    have hRO : R = O := (P.data i).chiV_injective (Eq.trans (Eq.symm (hs R hR)) hQ)
    exact hn (hRO ▸ hR)
  have heq : e.weightedMap (∑ Q : ↥(P.localFibre i j O), S.SA (S.child i j) Q.val) =
      e.weightedMap (e.unionSum (S.SA (S.child i j)) O) := by
    unfold Term.unionSum
    erw [map_sum, map_sum]
    exact @sum_subset _ _ _ (endoscopicClasses e.charts O) (P.localFibre i j O)
      (e.finite O).fintype ((he.2 i j).2.1 O).fintype
      (fun Q => e.weightedMap (S.SA (S.child i j) Q)) (hs O) hz
  exact ⟨h.1, h.2.trans heq⟩

private theorem transferred_sums (he : P.EndoscopicLocalization) (i : S.I)
    (ih : ∀ j Q, SumsOn ((P.data (S.child i j).val).fibre Q) (P.SA (S.child i j))
      (S.SA (S.child i j) Q)) (O : (S.input i).Class) :
    SumsOn ((P.data i).fibre O) (P.transferred i (fun j => P.SA (S.child i j)))
      (S.transferred (fun k => (S.input k).lift) i (fun j => S.SA (S.child i j)) O) :=
  SumsOn.total (fun j => term_sums he i j (ih j) O)

theorem SA_eq (P : S.Parameters) (i : S.Inner) :
    P.SA i = (P.data i.val).invariant -
      P.transferred i.val (fun j => P.SA (S.child i.val j)) := by
  unfold SA
  rw [WellFounded.fix_eq]

private theorem class_eq (i : S.Inner) :
    S.SA i = (S.input i.val).invariant -
      S.transferred (fun k => (S.input k).lift) i.val (fun j => S.SA (S.child i.val j)) := by
  unfold System.SA System.stableWith
  rw [WellFounded.fix_eq]

theorem AE_inner (P : S.Parameters) (i : S.Inner) :
    P.AE i.val = (P.data i.val).invariant := by
  unfold AE
  rw [dite_eq_left i.property]
  change _ + P.SA i = _
  rw [P.SA_eq i, add_sub_cancel]

theorem SA_sums (hr : ∀ i, (P.data i).RationalLocalization) (he : P.EndoscopicLocalization)
    (i : S.Inner) : ∀ O, SumsOn ((P.data i.val).fibre O) (P.SA i) (S.SA i O) := by
  induction i using (measure S.rank).wf.induction with
  | h i ih =>
    intro O
    have ht := transferred_sums he i.val
      (fun j => ih (S.child i.val j) (((S.family i.val).term j).smaller i.property)) O
    rw [P.SA_eq i, class_eq i]
    exact ((P.data i.val).invariant_sums (hr i.val) O).sub ht

theorem AE_sums (hr : ∀ i, (P.data i).RationalLocalization) (he : P.EndoscopicLocalization)
    (i : S.I) (O : (S.input i).Class) :
    SumsOn ((P.data i).fibre O) (P.AE i) (S.AE i O) := by
  by_cases hi : (S.input i).X.QuasiSplitInner
  · have h : S.AE i = (S.input i).invariant := by
      unfold System.AE
      rw [dite_eq_left hi, class_eq ⟨i, hi⟩, add_sub_cancel]
    rw [h, P.AE_inner ⟨i, hi⟩]
    exact (P.data i).invariant_sums (hr i) O
  · unfold AE System.AE
    rw [dite_eq_right hi, dite_eq_right hi, add_zero, add_zero]
    exact transferred_sums he i (fun j => SA_sums hr he (S.child i j)) O

theorem parameterLocalization : ParameterLocalizationStatement.{u} := by
  intro F _ _ V S P hr he
  exact ⟨fun i => (P.data i).invariant_sums (hr i), AE_sums hr he, SA_sums hr he, P.AE_inner⟩

end System.Parameters

end Langlands.Stabilization.Descent.GeometricCoefficients
