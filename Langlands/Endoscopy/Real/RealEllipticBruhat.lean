import Langlands.Endoscopy.Real.RealEllipticPivot
import Langlands.Endoscopy.Real.RealEllipticSpinProof

/-! # The opposite Bruhat cover of the paired spin group -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal EllipticFiltration EllipticPosition EllipticBigCell

local notation "δ" => EllipticFiltration.grade

variable {m : ℕ} {g : Spin m} {i j : Index m}

/-- Each column has a nonzero entry isolated in both its row and its column. -/
def Reduced (g : Spin m) : Prop := ∀ j, ∃ i, Pivot g i j

theorem column_nonzero (g : Spin m) (j : Index m) : ∃ i, vector m g i j ≠ 0 := by
  by_contra! hz
  have h := isometry g j j.swap
  simp [hz] at h

theorem row_nonzero (g : Spin m) (i : Index m) : ∃ j, vector m g i j ≠ 0 := by
  obtain ⟨j,hj⟩ := column_nonzero g⁻¹ i.swap
  exact ⟨j.swap, by simpa [inverse_entry] using hj⟩

theorem Reduced.inverse (h : Reduced g) : Reduced g⁻¹ := by
  intro i
  obtain ⟨j,hj⟩ := row_nonzero g i
  obtain ⟨k,p⟩ := h j
  have he : i = k := by by_contra hn; exact hj (p.column i hn)
  subst k
  exact ⟨j,p.inverse⟩

/-- After column reduction, apply the same procedure with negative grading to
an opposite column of the inverse, thereby clearing the original pivot row. -/
private theorem clear_row (hi : vector m g i j ≠ 0)
    (hc : ∀ k, k ≠ i → vector m g k j = 0)
    (hl : ∀ b, δ b < δ j → ∃ a, Pivot g a b) :
    ∃ v ∈ radical (-δ), Pivot (g * v) i j ∧ ∀ a b, Pivot g a b → Pivot (g * v) a b := by
  have hmin : ∀ k, vector m g⁻¹ k i.swap ≠ 0 → (-δ) j.swap ≤ (-δ) k := by
    intro k hk
    rw [inverse_entry, Sum.swap_swap] at hk
    have h : δ j ≤ δ k.swap := by
      by_contra! he
      obtain ⟨a,p⟩ := hl k.swap he
      have heq : i = a := by by_contra hn; exact hk (p.column i hn)
      subst a
      exact hi (p.row j (fun e => ne_of_gt he (congrArg δ e)))
    simpa [grade_swap] using h
  have hne : vector m g⁻¹ j.swap i.swap ≠ 0 := by simpa [inverse_entry] using hi
  obtain ⟨u,hu,hcol,hrow,hkeep⟩ := reduce_column (d := -δ)
    (fun a b e => degree_tie a b (neg_injective e)) hne hmin
  have he (a b : Index m) : vector m (g * u⁻¹) a b = vector m (u * g⁻¹) b.swap a.swap := by
    rw [show g * u⁻¹ = (u * g⁻¹)⁻¹ by rw [mul_inv_rev,inv_inv], inverse_entry]
  refine ⟨u⁻¹, (radical (-δ)).inv_mem hu, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [he, hrow]; exact hne
  · intro k hk
    rw [he, hrow, inverse_entry, Sum.swap_swap, Sum.swap_swap]
    exact hc k hk
  · intro k hk
    rw [he]
    exact hcol k.swap (swapped hk)
  · intro a b p
    simpa only [mul_inv_rev, inv_inv] using (hkeep b a p.inverse).inverse

private theorem isolate (g : Spin m) (j : Index m) (hl : ∀ b, δ b < δ j → ∃ a, Pivot g a b) :
    ∃ u ∈ radical δ, ∃ v ∈ radical (-δ), (∃ i, Pivot (u * g * v) i j) ∧
      ∀ a b, Pivot g a b → Pivot (u * g * v) a b := by
  let s := Finset.univ.filter (fun i => vector m g i j ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := column_nonzero g j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image s δ hs
  have hne := (Finset.mem_filter.mp hi).2
  obtain ⟨u,hu,hc,he,hp⟩ := reduce_column degree_tie hne
    (fun k hk => hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
  obtain ⟨v,hv,hij,hv'⟩ := clear_row (g := u * g) (i := i) (j := j)
    (by rw [he]; exact hne) hc (by
      intro b hb
      obtain ⟨a,p⟩ := hl b hb
      exact ⟨a,hp a b p⟩)
  exact ⟨u,hu,v,hv,⟨i,hij⟩,fun a b p => hv' a b (hp a b p)⟩

private theorem reduce_outside (s : Finset (Index m)) (g : Spin m)
    (hs : ∀ j, j ∉ s → ∃ i, Pivot g i j) :
    ∃ u ∈ radical δ, ∃ v ∈ radical (-δ), Reduced (u * g * v) := by
  induction s using Finset.strongInductionOn generalizing g with | _ s ih
  by_cases hn : s.Nonempty
  · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s δ hn
    obtain ⟨u,hu,v,hv,p,hkeep⟩ := isolate g j (fun b hb => hs b (fun h => (hmin b h).not_gt hb))
    have hh : ∀ k, k ∉ s.erase j → ∃ i, Pivot (u * g * v) i k := by
      intro k hk
      by_cases e : k = j
      · subst k; exact p
      obtain ⟨i,hi⟩ := hs k (fun h => hk (Finset.mem_erase.mpr ⟨e,h⟩))
      exact ⟨i,hkeep i k hi⟩
    obtain ⟨a,ha,b,hb,hr⟩ := ih _ (Finset.erase_ssubset hj) (u * g * v) hh
    exact ⟨a * u, (radical δ).mul_mem ha hu, v * b, (radical (-δ)).mul_mem hv hb,
      by simpa only [mul_assoc] using hr⟩
  · refine ⟨1, (radical δ).one_mem, 1, (radical (-δ)).one_mem, ?_⟩
    rw [one_mul, mul_one]
    exact fun j => hs j (fun hj => hn ⟨j,hj⟩)

theorem reduce (g : Spin m) : ∃ u ∈ radical δ, ∃ v ∈ radical (-δ), Reduced (u * g * v) :=
  reduce_outside Finset.univ g (by simp)

private theorem diagonal_of_off_diagonal (ho : ∀ a b, a ≠ b → vector m g a b = 0) :
    Monomial 1 (vector m g) := by
  have hn (i : Index m) : vector m g i i ≠ 0 := by
    obtain ⟨j,hj⟩ := row_nonzero g i
    have he : i = j := by by_contra h; exact hj (ho i j h)
    rwa [← he] at hj
  refine ⟨fun i => Units.mk0 (vector m g i i) (hn i), fun i j => ?_⟩
  by_cases h : i = j
  · subst j; simp
  simp [h, ho i j h]

variable [NeZero m]

theorem Reduced.conjugate (h : Reduced g) {x : Spin m} (hx : x ∈ (embed m).range) :
    g * x * g⁻¹ ∈ (embed m).range := by
  obtain ⟨t,rfl⟩ := hx
  apply (vectorTorus m).toral realEllipticSpin
  apply diagonal_of_off_diagonal
  intro i j hij
  rw [map_mul, map_mul, weights, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.mul_diagonal]
  obtain ⟨a,p⟩ := h k
  by_cases e : i = a
  · subst a
    rw [p.inverse.row j hij.symm, mul_zero]
  rw [p.column i e, zero_mul, zero_mul]

theorem Reduced.normalizes (h : Reduced g) : g ∈ Subgroup.normalizer (embed m).range := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => h.conjugate hx, fun hx => ?_⟩
  simpa [mul_assoc] using h.inverse.conjugate hx

/-- The vector matrix reduction lifts directly to the opposite Bruhat cover
because every operation was carried out by spin elements. -/
theorem oppositeCover (m : ℕ) [NeZero m] : OppositeCover (radical (m := m) δ)
    (Subgroup.normalizer (embed m).range) (radical (-δ)) := by
  intro g
  obtain ⟨u,hu,v,hv,h⟩ := reduce g
  refine ⟨u⁻¹, (radical δ).inv_mem hu, ⟨u * g * v, h.normalizes⟩,
    v⁻¹, (radical (-δ)).inv_mem hv, ?_⟩
  change g = u⁻¹ * (u * g * v) * v⁻¹
  group

end Langlands.Endoscopy.Real.EllipticClifford
