import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixInversions
import Langlands.Group.GL.TriangularParabolic
import Mathlib.Order.Preorder.Finite

/-! # Elementary descents for mirror-compatible permutations

See `PrincipalSeriesDescent.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open PrincipalSeries GeneralLinear

variable {n : ℕ}

private theorem block_mono (b : BlockShape n) : Monotone b.coordinateBlock := by
  intro i j hij
  by_contra! h
  have hlt := b.index_lt_index_of_block_lt h (b.indexEquiv.symm j).2 (b.indexEquiv.symm i).2
  change b.indexEquiv (b.indexEquiv.symm j) < b.indexEquiv (b.indexEquiv.symm i) at hlt
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hlt
  exact hij.not_gt hlt

private theorem exists_adjacent_descent {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ p q : Fin n, q.val = p.val + 1 ∧ σ q < σ p := by
  cases n with
  | zero => exact (hσ (Subsingleton.elim _ _)).elim
  | succ n =>
    by_contra! h
    apply hσ
    have hm : StrictMono σ := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      exact lt_of_le_of_ne (h _ _ rfl) (σ.injective.ne Fin.castSucc_lt_succ.ne)
    apply Equiv.ext
    intro i
    exact hm.apply_eq

variable {S : Type*} [CommRing S] [TopologicalSpace S] (C : SimilitudeModel S n)
  [LinearOrder C.unitary.W]

/-- The four matrix forms of an elementary positive nonmultipliable root. -/
inductive IsElementaryEntry : C.MatrixEntry → Prop
  | split (w : C.unitary.PairedIndex) (p q : Fin n) (hpq : q.val = p.val + 1) :
      IsElementaryEntry (w.val, p, q)
  | inert (w : C.unitary.FixedIndex) (p q : Fin n) (hpq : q.val = p.val + 1) (hq : q < q.rev) :
      IsElementaryEntry (w.val, p, q)
  | middle (w : C.unitary.FixedIndex) (p : Fin n) (hp : p.rev.val = p.val + 1) :
      IsElementaryEntry (w.val, p, p.rev)
  | odd (w : C.unitary.FixedIndex) (p : Fin n) (hp : p.rev.val = p.val + 2) :
      IsElementaryEntry (w.val, p, p.rev)

variable {C}

theorem IsElementaryEntry.lt {e : C.MatrixEntry} (h : C.IsElementaryEntry e) :
    e.2.1 < e.2.2 := by
  cases h <;> simp only [Fin.lt_def] <;> omega

theorem IsElementaryEntry.not_middle {e : C.MatrixEntry} (h : C.IsElementaryEntry e) :
    ¬ C.IsMiddleEntry e := by
  have he := h.lt.ne
  cases h with
  | split w p q hpq =>
    rintro (ha | ha) <;> exact w.property.ne' (congrArg Prod.fst ha)
  | inert w p q hpq hq =>
    have hp := Fin.val_rev p
    have hq' := Fin.val_rev q
    rintro (ha | ha)
    · have h' : p.rev = p := congrArg Prod.snd ha
      omega
    · exact hq.ne' (congrArg Prod.snd ha)
  | middle w p _ | odd w p _ =>
    exact IsLongEntry.not_middle (Prod.ext w.property rfl) he

variable {σ : C.unitary.W → Equiv.Perm (Fin n)}

omit [LinearOrder C.unitary.W] in
private theorem mirror_descent (hσ : C.IsMirrorFamily σ) {w : C.unitary.W} {p q : Fin n}
    (h : σ w q < σ w p) : σ (C.unitary.bar w) p.rev < σ (C.unitary.bar w) q.rev := by
  rw [hσ, hσ, Fin.rev_rev, Fin.rev_rev, Fin.rev_lt_rev]
  exact h

private theorem fixed_descent (hσ : C.IsMirrorFamily σ) (w : C.unitary.FixedIndex)
    {p q : Fin n} (hpq : q.val = p.val + 1) (h : σ w q < σ w p) (hp : q ≤ p.rev) :
    ∃ e, C.IsElementaryEntry e ∧ σ e.1 e.2.2 < σ e.1 e.2.1 := by
  have h₁ := Fin.val_rev p
  have h₂ := Fin.val_rev q
  rcases lt_trichotomy q q.rev with hq | hq | hq
  · exact ⟨_, .inert w p q hpq hq, h⟩
  · have hm := mirror_descent hσ h
    rw [w.property, ← hq] at hm
    exact ⟨_, .odd w p (by omega), hm.trans h⟩
  · have he : q = p.rev := by omega
    subst q
    exact ⟨_, .middle w p hpq, h⟩

/-- A nontrivial mirror-compatible family reverses an elementary entry. -/
theorem exists_elementary_descent (hσ : C.IsMirrorFamily σ) (hne : σ ≠ 1) :
    ∃ e, C.IsElementaryEntry e ∧ σ e.1 e.2.2 < σ e.1 e.2.1 := by
  obtain ⟨w, hw⟩ : ∃ w, σ w ≠ 1 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨p, q, hpq, h⟩ := exists_adjacent_descent hw
  have h₁ := Fin.val_rev p
  have h₂ := Fin.val_rev q
  have hrev : p.rev.val = q.rev.val + 1 := by omega
  have hm := mirror_descent hσ h
  rcases lt_trichotomy w (C.unitary.bar w) with hb | hb | hb
  · exact ⟨_, .split ⟨w, hb⟩ p q hpq, h⟩
  · let v : C.unitary.FixedIndex := ⟨w, hb.symm⟩
    rcases le_or_gt q p.rev with he | he
    · exact fixed_descent hσ v hpq h he
    · rw [← hb] at hm
      exact fixed_descent hσ v hrev hm (by rw [Fin.rev_rev]; exact he.le)
  · have hb' : C.unitary.bar w < C.unitary.bar (C.unitary.bar w) := by
      rw [C.unitary.bar_involutive]; exact hb
    exact ⟨_, .split ⟨_, hb'⟩ _ _ hrev, hm⟩

namespace MatrixChart

variable [IsTopologicalRing S] [T2Space S] [NeZero n]
  {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  (M : C.MatrixChart B) {P : Option (StandardLeviShape C.unitary)}

omit [LinearOrder C.unitary.W] in
/-- Block preservation forces a descent to lie entirely inside a single block. -/
theorem isPositiveEntry_of_descent (hb : M.PreservesBlocks P) (x : B.W) {e : C.MatrixEntry}
    (he : e.2.1 < e.2.2) (hx : M.model.weylPerm x e.1 e.2.2 < M.model.weylPerm x e.1 e.2.1) :
    C.IsPositiveEntry P e := by
  refine ⟨he, fun Q hQ => le_antisymm (block_mono _ he.le) ?_⟩
  have h := block_mono (Q.blocks e.1) hx.le
  rw [hb x Q hQ, hb x Q hQ] at h
  exact h

/-- Choose a left descent for any nonidentity Weyl class in the group or a standard Levi. -/
theorem exists_left_descent (hb : M.PreservesBlocks P) {x : B.W} (hx : x ≠ 1) :
    ∃ e, C.IsElementaryEntry e ∧ C.IsRootEntry P e ∧
      M.model.weylPerm x⁻¹ e.1 e.2.2 < M.model.weylPerm x⁻¹ e.1 e.2.1 := by
  have hn : M.model.weylPerm x⁻¹ ≠ 1 := by
    intro h
    apply inv_ne_one.mpr hx
    apply M.model.weylPerm_injective
    exact h.trans (map_one M.model.weylPermHom).symm
  obtain ⟨e, he, h⟩ := exists_elementary_descent (M.isMirrorFamily_weylPerm x⁻¹) hn
  exact ⟨e, he, ⟨M.isPositiveEntry_of_descent hb _ he.lt h, he.not_middle⟩, h⟩

end MatrixChart
end Langlands.BaseChange.Unitary.SimilitudeModel
