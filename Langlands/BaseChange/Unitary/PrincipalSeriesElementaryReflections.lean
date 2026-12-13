import Langlands.BaseChange.Unitary.PrincipalSeriesDescent
import Langlands.BaseChange.Unitary.PrincipalSeriesSplitStep
import Langlands.BaseChange.Unitary.PrincipalSeriesInertStep
import Langlands.BaseChange.Unitary.PrincipalSeriesMiddleStep
import Langlands.BaseChange.Unitary.PrincipalSeriesOddMiddleStep

/-! # Inversions of elementary reflections

See `PrincipalSeriesElementaryReflections.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)
  [LinearOrder C.unitary.W]

private theorem pair_swap (d : DecidableEq (C.unitary.W × Fin n)) (v w : C.unitary.W) (p q i : Fin n) :
    @Equiv.swap _ d (w,p) (w,q) (v,i) = (v, if v = w then Equiv.swap p q i else i) := by
  by_cases hv : v = w
  · subst v
    simp only [Equiv.swap_apply_def, Prod.mk.injEq, true_and, ↓reduceIte]
    split_ifs <;> rfl
  · simp [Equiv.swap_apply_def, hv]

private theorem reflection_component (w : C.unitary.W) (p q : Fin n)
    (hl : ¬ C.IsLongEntry (w,p,q)) (v : C.unitary.W) (i : Fin n) :
    C.entryReflectionFamily (w,p,q) v i =
      (if v = w then Equiv.swap p q else (1 : Equiv.Perm (Fin n)))
        ((if v = C.unitary.bar w then Equiv.swap p.rev q.rev else (1 : Equiv.Perm (Fin n))) i) := by
  change (C.entryReflectionPerm (w,p,q) (v,i)).2 = _
  simp only [entryReflectionPerm, hl, ↓reduceIte, Equiv.Perm.mul_apply, indexConj]
  rw [C.pair_swap, C.pair_swap]
  split_ifs <;> rfl

theorem entryReflectionFamily_split (w : C.unitary.PairedIndex) (p q : Fin n) :
    C.entryReflectionFamily (w.val,p,q) = C.splitPerm w p q := by
  have hl : ¬ C.IsLongEntry (w.val,p,q) := fun h => w.property.ne' (congrArg Prod.fst h)
  funext v
  apply Equiv.ext
  intro i
  rw [C.reflection_component _ _ _ hl]
  by_cases h : v = w.val
  · subst v
    rw [C.splitPerm_self, ite_eq_left rfl, ite_eq_right w.property.ne]
    rfl
  · simp [splitPerm, h]

theorem entryReflectionFamily_inert (w : C.unitary.FixedIndex) {p q : Fin n}
    (hpq : q.val = p.val + 1) (hq : q < q.rev) :
    C.entryReflectionFamily (w.val,p,q) = C.inertPerm w p q := by
  have hl : ¬ C.IsLongEntry (w.val,p,q) := by
    intro h
    have he : p.rev = q := congrArg Prod.snd h
    have := Fin.val_rev p
    have := Fin.val_rev q
    omega
  funext v
  apply Equiv.ext
  intro i
  rw [C.reflection_component _ _ _ hl, w.property, Equiv.swap_comm p.rev q.rev]
  unfold inertPerm
  split_ifs <;> rfl

theorem entryReflectionFamily_middle (w : C.unitary.FixedIndex) (p : Fin n) :
    C.entryReflectionFamily (w.val,p,p.rev) = C.middlePerm w p := by
  have hl : C.IsLongEntry (w.val,p,p.rev) := Prod.ext w.property rfl
  funext v
  apply Equiv.ext
  intro i
  change (C.entryReflectionPerm (w.val,p,p.rev) (v,i)).2 = _
  simp only [entryReflectionPerm, hl, ↓reduceIte, middlePerm]
  rw [C.pair_swap]
  split_ifs <;> rfl

omit [LinearOrder C.unitary.W] in
/-- The order on the two endpoints is reversed by the given permutation family. -/
def Reverses (σ : C.unitary.W → Equiv.Perm (Fin n)) (e : C.MatrixEntry) : Prop :=
  σ e.1 e.2.2 < σ e.1 e.2.1

variable {C} {e f : C.MatrixEntry} {σ : C.unitary.W → Equiv.Perm (Fin n)}

omit [LinearOrder C.unitary.W] in
theorem Reverses.mirror (h : C.Reverses σ e) (hσ : C.IsMirrorFamily σ) :
    C.Reverses σ (C.mirrorEntry e) := by
  simp only [Reverses, mirrorEntry]
  rw [hσ, hσ, Fin.rev_rev, Fin.rev_rev, Fin.rev_lt_rev]
  exact h

theorem IsElementaryEntry.swap_endpoints (he : C.IsElementaryEntry e) :
    C.entryReflectionFamily e e.1 e.2.1 = e.2.2 ∧
      C.entryReflectionFamily e e.1 e.2.2 = e.2.1 := by
  cases he with
  | split w p q _ => simp only [C.entryReflectionFamily_split, C.splitPerm_self,
      Equiv.swap_apply_left, Equiv.swap_apply_right, and_self]
  | inert w p q hpq hq =>
    simp only [C.entryReflectionFamily_inert w hpq hq, C.inertPerm_self,
      inertSwap_apply_p hpq hq, inertSwap_apply_q hpq hq, and_self]
  | middle w p _ | odd w p _ =>
    simp only [C.entryReflectionFamily_middle, C.middlePerm_self,
      Equiv.swap_apply_left, Equiv.swap_apply_right, and_self]

omit [LinearOrder C.unitary.W] in
private theorem mirror_inv (he : f = e ∨ f = C.mirrorEntry e) :
    (¬ C.IsMiddleEntry f → f = e ∨ f = C.mirrorEntry e) ∧
      ∀ σ, C.IsMirrorFamily σ → C.Reverses σ e → C.Reverses σ f := by
  refine ⟨fun _ => he, fun σ hσ h => ?_⟩
  rcases he with rfl | rfl
  · exact h
  · exact h.mirror hσ

omit [LinearOrder C.unitary.W] in
private theorem odd_reversal (w : C.unitary.FixedIndex) {p : Fin n}
    (hp : p.rev.val = p.val + 2) (hσ : C.IsMirrorFamily σ)
    (h : C.Reverses σ (w.val,p,p.rev)) :
    σ w (oddMid hp) < σ w p ∧ σ w p.rev < σ w (oddMid hp) := by
  have hr (k : Fin n) : σ w k.rev = (σ w k).rev := by
    simpa only [w.property, Fin.rev_rev] using hσ w k.rev
  have hm := hr (oddMid hp)
  rw [oddMid_rev] at hm
  change σ w p.rev < σ w p at h
  rw [hr] at h ⊢
  have := Fin.val_rev (σ w p)
  have := Fin.val_rev (σ w (oddMid hp))
  omega

/-- Every reversed pair is also reversed by any mirror family descending at `e`.
Away from the fixed midpoint the reversed pairs are just `e` and its mirror. -/
theorem IsElementaryEntry.reversed_pairs (he : C.IsElementaryEntry e) (hf : f.2.1 < f.2.2)
    (h : C.Reverses (C.entryReflectionFamily e) f) :
    (¬ C.IsMiddleEntry f → f = e ∨ f = C.mirrorEntry e) ∧
      ∀ σ, C.IsMirrorFamily σ → C.Reverses σ e → C.Reverses σ f := by
  rcases f with ⟨v,i,j⟩
  change i < j at hf
  change C.entryReflectionFamily e v j < C.entryReflectionFamily e v i at h
  cases he with
  | split w p q hpq =>
    rw [C.entryReflectionFamily_split] at h
    apply mirror_inv
    by_cases hv : v = w.val
    · subst v
      rw [C.splitPerm_self] at h
      left
      have hij : i = p ∧ j = q := Classical.byContradiction fun a => h.not_gt (swap_lt_swap_of_adjacent hpq hf a)
      rw [hij.1, hij.2]
    by_cases hb : v = C.unitary.bar w
    · subst v
      rw [C.splitPerm_bar, Equiv.swap_comm p.rev q.rev] at h
      right
      have ha : p.rev.val = q.rev.val + 1 := by rw [Fin.val_rev, Fin.val_rev]; omega
      have hij : i = q.rev ∧ j = p.rev := Classical.byContradiction fun a => h.not_gt (swap_lt_swap_of_adjacent ha hf a)
      rw [hij.1, hij.2]; rfl
    rw [C.splitPerm_of_ne w p q hv hb] at h
    exact (hf.not_gt h).elim
  | inert w p q hpq hq =>
    rw [C.entryReflectionFamily_inert w hpq hq] at h
    apply mirror_inv
    by_cases hv : v = w.val
    · subst v
      rw [C.inertPerm_self] at h
      by_cases h₁ : i = p ∧ j = q
      · left; rw [h₁.1, h₁.2]
      by_cases h₂ : i = q.rev ∧ j = p.rev
      · right; simp only [mirrorEntry, h₂.1, h₂.2, w.property]
      exact (h.not_gt (inertSwap_lt hpq hq hf h₁ h₂)).elim
    rw [C.inertPerm_of_ne w p q hv] at h
    exact (hf.not_gt h).elim
  | middle w p hp =>
    rw [C.entryReflectionFamily_middle] at h
    by_cases hv : v = w.val
    · subst v
      rw [C.middlePerm_self] at h
      apply mirror_inv
      left
      have hij : i = p ∧ j = p.rev := Classical.byContradiction fun a => h.not_gt (swap_lt_swap_of_adjacent hp hf a)
      rw [hij.1, hij.2]
    rw [C.middlePerm_of_ne w p hv] at h
    exact (hf.not_gt h).elim
  | odd w p hp =>
    rw [C.entryReflectionFamily_middle] at h
    by_cases hv : v = w.val
    · subst v
      rw [C.middlePerm_self] at h
      have hm : C.indexConj (w.val, oddMid hp) = (w.val, oddMid hp) :=
        Prod.ext w.property (oddMid_rev hp)
      by_cases h₁ : i = p ∧ j = oddMid hp
      · rw [h₁.1, h₁.2]
        exact ⟨fun h => (h (.inr hm)).elim, fun _ hσ h => (odd_reversal w hp hσ h).1⟩
      by_cases h₂ : i = p ∧ j = p.rev
      · rw [h₂.1, h₂.2]
        exact mirror_inv (.inl rfl)
      by_cases h₃ : i = oddMid hp ∧ j = p.rev
      · rw [h₃.1, h₃.2]
        exact ⟨fun h => (h (.inl hm)).elim, fun _ hσ h => (odd_reversal w hp hσ h).2⟩
      exact (h.not_gt (swap_lt_swap_of_gap (oddMid_val hp) hp hf h₁ h₂ h₃)).elim
    rw [C.middlePerm_of_ne w p hv] at h
    exact (hf.not_gt h).elim

theorem IsElementaryEntry.inv_reflection (he : C.IsElementaryEntry e) (v : C.unitary.W) :
    (C.entryReflectionFamily e v)⁻¹ = C.entryReflectionFamily e v := by
  cases he with
  | split w p q _ =>
    rw [C.entryReflectionFamily_split, splitPerm]
    split_ifs <;> simp
  | middle w p _ | odd w p _ =>
    rw [C.entryReflectionFamily_middle, middlePerm]
    split_ifs <;> simp
  | inert w p q hpq hq =>
    rw [C.entryReflectionFamily_inert w hpq hq, inertPerm]
    split_ifs
    · have h₁ := Fin.val_rev p
      have h₂ := Fin.val_rev q
      have hd : [p,q,q.rev,p.rev].Nodup := by
        have h : p < q := by omega
        have hr : q.rev < p.rev := Fin.rev_lt_rev.mpr h
        simp [h.ne, hq.ne, hr.ne, (h.trans hq).ne, (hq.trans hr).ne, ((h.trans hq).trans hr).ne]
      simp [inertSwap, mul_inv_rev]
      exact (Equiv.Perm.disjoint_swap_swap hd).commute.symm
    · exact inv_one

open PrincipalSeries

variable [IsTopologicalRing S] [T2Space S] [NeZero n]
  {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  (M : C.MatrixChart B) {P : Option (StandardLeviShape C.unitary)}
  {T : TorusCoordinates B} {R : RootData T}

theorem MatrixChart.inversions_elementary (hR : C.HasMatrixRootData T R M.incl P)
    (he : C.IsElementaryEntry e) {j : Fin R.count} (hj : R.root j = M.entryWeightHom T e)
    {s : B.W} (hs : M.model.weylPerm s = C.entryReflectionFamily e) :
    R.inversions s = {j} := by
  apply M.inversions_eq_singleton hR hj
  · rw [hs, he.swap_endpoints.1, he.swap_endpoints.2]
    exact he.lt
  · intro f hf h
    rw [hs] at h
    exact (he.reversed_pairs hf.1.1 h).1 hf.2

/-- Removing the elementary left factor makes its own root positive under inverse transport. -/
theorem MatrixChart.mapsRoot_elementary (hR : C.HasMatrixRootData T R M.incl P)
    (hb : M.PreservesBlocks P) (D : C.EntryDegrees T.q)
    (he : C.IsElementaryEntry e) {j : Fin R.count} (hj : R.root j = M.entryWeightHom T e)
    {s x : B.W} (hs : M.model.weylPerm s = C.entryReflectionFamily e)
    (hx : C.Reverses (M.model.weylPerm (s * x)⁻¹) e) :
    ∃ i, R.MapsRoot x i j ∧ R.kind i = R.kind j := by
  apply M.exists_mapsRoot hR hb D x hj
  have hw : M.model.weylPerm x⁻¹ e.1 = M.model.weylPerm (s * x)⁻¹ e.1 * M.model.weylPerm s e.1 := by
    change M.model.weylPermHom x⁻¹ e.1 = (M.model.weylPermHom (s * x)⁻¹ * M.model.weylPermHom s) e.1
    rw [← map_mul, mul_inv_rev, inv_mul_cancel_right]
  rw [hw, hs, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he.swap_endpoints.1, he.swap_endpoints.2]
  exact hx

end Langlands.BaseChange.Unitary.SimilitudeModel
