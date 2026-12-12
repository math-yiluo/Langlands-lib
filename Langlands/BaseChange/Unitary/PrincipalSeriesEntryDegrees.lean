import Langlands.BaseChange.Unitary.PrincipalSeriesEntryWeights

/-! # Residue degrees and rank-one types of positive entry weights

See `PrincipalSeriesEntryDegrees.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open PrincipalSeries

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The arithmetic of residue degrees used in counting matrix entries. -/
structure EntryDegrees (q : ℕ) where
  degree : C.unitary.W → ℕ
  card_eq : ∀ w, (C.unitary.localData w).residueCardinality = q ^ degree w
  bar_eq : ∀ w, degree (C.unitary.bar w) = degree w
  even : ∀ w, C.unitary.bar w = w → Even (degree w)

variable {C} {q : ℕ} (D : C.EntryDegrees q)

theorem EntryDegrees.pos (w : C.unitary.W) : 0 < D.degree w := by
  by_contra! h
  have hq := (C.unitary.localData w).residueCardinality_gt_one
  rw [D.card_eq, Nat.eq_zero_of_le_zero h, pow_zero] at hq
  exact lt_irrefl _ hq

variable (C)

/-- Positive entries whose weights are maximal on their rays. -/
def IsRootEntry (P : Option (StandardLeviShape C.unitary)) (e : C.MatrixEntry) : Prop :=
  C.IsPositiveEntry P e ∧ ¬ C.IsMiddleEntry e

theorem mirrorEntry_eq_iff_isLongEntry (e : C.MatrixEntry) :
    C.mirrorEntry e = e ↔ C.IsLongEntry e := by
  rcases e with ⟨w, i, j⟩
  change (C.unitary.bar w, j.rev, i.rev) = (w, i, j) ↔ (C.unitary.bar w, i.rev) = (w, j)
  simp only [Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [← h.2, Fin.rev_rev], h.2⟩⟩

theorem IsLongEntry.not_middle {C : SimilitudeModel S n} {e : C.MatrixEntry}
    (hl : C.IsLongEntry e) (he : e.2.1 ≠ e.2.2) : ¬ C.IsMiddleEntry e := by
  rintro (ha | hb)
  · exact he (congrArg Prod.snd (ha.symm.trans hl))
  · exact he (congrArg Prod.snd (C.indexConj_injective (Eq.trans hl hb.symm)))

namespace MatrixChart

variable [IsTopologicalRing S] [T2Space S] [NeZero n]
variable {C} {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  (M : C.MatrixChart B) (T : TorusCoordinates B) (P : Option (StandardLeviShape C.unitary))

/-- A positive entry weight of which the given weight is twice the value. -/
def HasHalfEntry (e : C.MatrixEntry) : Prop :=
  ∃ f, C.IsPositiveEntry P f ∧ ∀ τ, M.entryWeightHom T e τ = 2 * M.entryWeightHom T f τ

theorem long_middle_of_double {e f : C.MatrixEntry}
    (he : e.2.1 ≠ e.2.2) (hf : f.2.1 ≠ f.2.2)
    (h : ∀ τ, M.entryWeightHom T e τ = 2 * M.entryWeightHom T f τ) :
    C.IsLongEntry e ∧ C.IsMiddleEntry f ∧ f.1 = e.1 := by
  obtain ⟨hl, c, hc, h' | h'⟩ := M.long_and_middle_of_entryWeightHom_eq_two_mul T he hf h
  · subst f
    exact ⟨hl, Or.inr hc, rfl⟩
  · subst f
    exact ⟨hl, Or.inl hc, rfl⟩

private theorem exists_double_of_right_fixed (w : C.unitary.W) (i j : Fin n)
    (he : C.IsPositiveEntry P (w, i, j)) (hj : C.indexConj (w, j) = (w, j)) :
    ∃ e, C.IsRootEntry P e ∧ ∀ τ, M.entryWeightHom T e τ = 2 * M.entryWeightHom T (w, i, j) τ := by
  have hw : C.unitary.bar w = w := congrArg Prod.fst hj
  have hj' : j.rev = j := congrArg Prod.snd hj
  have hf := (C.isPositiveEntry_mirrorEntry_iff P _).mpr he
  change C.IsPositiveEntry P (C.unitary.bar w, j.rev, i.rev) at hf
  rw [hw, hj'] at hf
  have hij : i < i.rev := lt_trans he.1 hf.1
  have hl : C.IsLongEntry (w, i, i.rev) := Prod.ext hw rfl
  exact ⟨(w, i, i.rev), ⟨⟨hij, fun Q hQ => (he.2 Q hQ).trans (hf.2 Q hQ)⟩,
    hl.not_middle hij.ne⟩, M.entryWeightHom_long_eq_two_mul T _ _ _ _ hl hj⟩

/-- Joining the outer endpoints of an entry through the middle and its mirror doubles
its weight. The outer endpoints remain in the same block by transitivity. -/
theorem exists_double_of_middle {f : C.MatrixEntry} (hf : C.IsPositiveEntry P f)
    (hm : C.IsMiddleEntry f) :
    ∃ e, C.IsRootEntry P e ∧ ∀ τ, M.entryWeightHom T e τ = 2 * M.entryWeightHom T f τ := by
  rcases hm with hi | hj
  · have hh : C.indexConj ((C.mirrorEntry f).1, (C.mirrorEntry f).2.2) =
        ((C.mirrorEntry f).1, (C.mirrorEntry f).2.2) := congrArg C.indexConj hi
    obtain ⟨e, he, h⟩ := M.exists_double_of_right_fixed T P _ _ _
      ((C.isPositiveEntry_mirrorEntry_iff P f).mpr hf) hh
    refine ⟨e, he, fun τ => ?_⟩
    rw [← M.entryWeightHom_mirrorEntry T f]
    exact h τ
  · exact M.exists_double_of_right_fixed T P _ _ _ hf hj

open Classical in
/-- The residue field for a long entry is the fixed field. The short weight on the same
ray, when present, gives the multipliable rank-one type. -/
def entryKind (e : C.MatrixEntry) : RankOneKind :=
  if C.IsLongEntry e then
    if M.HasHalfEntry T P e then .multipliable (D.degree e.1 / 2) else .reduced (D.degree e.1 / 2)
  else .reduced (D.degree e.1)

open Classical in
theorem entryKind_pos (e : C.MatrixEntry) : 0 < (entryKind D M T P e).residueDegree := by
  have hp := D.pos e.1
  by_cases hl : C.IsLongEntry e
  · have h := D.even e.1 (congrArg Prod.fst hl)
    obtain ⟨k, hk⟩ := h
    by_cases hh : M.HasHalfEntry T P e <;>
      simp only [entryKind, hl, hh, ↓reduceIte, RankOneKind.residueDegree] <;> omega
  · simpa only [entryKind, hl, ↓reduceIte, RankOneKind.residueDegree] using hp

open Classical in
/-- Sum of coefficient-field degrees over positive entries satisfying a predicate. -/
def degreeSum (p : C.MatrixEntry → Prop) : ℕ := by
  letI : Fintype C.unitary.W := Fintype.ofFinite _
  exact ∑ e ∈ (Finset.univ.filter (C.IsPositiveEntry P)).filter p, D.degree e.1

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
open Classical in
private theorem degreeSum_pair {p : C.MatrixEntry → Prop} {e : C.MatrixEntry}
    (he : C.IsPositiveEntry P e) (hp : ∀ f, C.IsPositiveEntry P f →
      (p f ↔ f = e ∨ f = C.mirrorEntry e)) :
    degreeSum D P p = if C.IsLongEntry e then D.degree e.1 else 2 * D.degree e.1 := by
  let : Fintype C.unitary.W := Fintype.ofFinite _
  have hs : (Finset.univ.filter (C.IsPositiveEntry P)).filter p = {C.mirrorEntry e, e} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact fun h => ((hp f h.1).mp h.2).symm
    · intro h
      have hf : C.IsPositiveEntry P f := by
        rcases h with rfl | rfl
        · exact (C.isPositiveEntry_mirrorEntry_iff P e).mpr he
        · exact he
      exact ⟨hf, (hp f hf).mpr h.symm⟩
  unfold degreeSum
  rw [hs]
  by_cases hl : C.IsLongEntry e
  · simp [hl, (C.mirrorEntry_eq_iff_isLongEntry _).mpr hl]
  · have hne : C.mirrorEntry e ≠ e := mt (C.mirrorEntry_eq_iff_isLongEntry _).mp hl
    rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
    simp [hl, mirrorEntry, D.bar_eq, two_mul]

open Classical in
/-- The weighted number of occurrences of the root itself. -/
theorem degreeSum_root {e : C.MatrixEntry} (he : C.IsPositiveEntry P e) :
    degreeSum D P (fun f => ⇑(M.entryWeightHom T e) = C.entryWeight T M.incl f) =
      2 * (entryKind D M T P e).residueDegree := by
  rw [degreeSum_pair D P he]
  · by_cases hl : C.IsLongEntry e
    · obtain ⟨k, hk⟩ := D.even e.1 (congrArg Prod.fst hl)
      by_cases hh : M.HasHalfEntry T P e <;>
        simp only [entryKind, hl, hh, ↓reduceIte, RankOneKind.residueDegree] <;> omega
    · simp [entryKind, hl, RankOneKind.residueDegree]
  · intro f hf
    rw [← M.entryWeightHom_eq_iff T hf.1.ne he.1.ne]
    exact ⟨fun h => AddMonoidHom.ext (congrFun h.symm), fun h => congrArg DFunLike.coe h.symm⟩

open Classical in
/-- The weighted number of occurrences of the half-root. -/
theorem degreeSum_half {e : C.MatrixEntry} (he : C.IsPositiveEntry P e) :
    degreeSum D P (fun f => ∀ τ, M.entryWeightHom T e τ = 2 * C.entryWeight T M.incl f τ) =
      match entryKind D M T P e with
      | .reduced _ => 0
      | .multipliable k => 4 * k := by
  by_cases hh : M.HasHalfEntry T P e
  · obtain ⟨f, hf, h⟩ := hh
    obtain ⟨hl, hm, hw⟩ := M.long_middle_of_double T he.1.ne hf.1.ne h
    have hn : ¬ C.IsLongEntry f := fun h' => h'.not_middle hf.1.ne hm
    have hh : M.HasHalfEntry T P e := ⟨f, hf, h⟩
    rw [degreeSum_pair D P hf]
    · obtain ⟨k, hk⟩ := D.even e.1 (congrArg Prod.fst hl)
      simp only [entryKind, hl, hh, hn, ↓reduceIte, hw]
      change 2 * D.degree e.1 = 4 * (D.degree e.1 / 2)
      omega
    · intro g hg
      rw [← M.entryWeightHom_eq_iff T hg.1.ne hf.1.ne]
      change (∀ τ, M.entryWeightHom T e τ = 2 * M.entryWeightHom T g τ) ↔ _
      constructor
      · intro hg'
        exact AddMonoidHom.ext fun τ => mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
          ((hg' τ).symm.trans (h τ))
      · intro hg'
        rw [hg']
        exact h
  · let : Fintype C.unitary.W := Fintype.ofFinite _
    have hs : (Finset.univ.filter (C.IsPositiveEntry P)).filter
        (fun f => ∀ τ, M.entryWeightHom T e τ = 2 * C.entryWeight T M.incl f τ) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨hf, h⟩ := Finset.mem_filter.mp hf
      exact hh ⟨f, (Finset.mem_filter.mp hf).2, h⟩
    unfold degreeSum
    rw [hs, Finset.sum_empty]
    by_cases hl : C.IsLongEntry e <;> simp [entryKind, hl, hh]

end MatrixChart

end Langlands.BaseChange.Unitary.SimilitudeModel
