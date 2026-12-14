import Langlands.Representation.RealReductive.ZuckermanCochainLevels

/-! # Vanishing from leading terms of the coefficient action -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean Langlands.Algebra.HarishChandra Module KoszulIndex

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V I K J T : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {t : LieSubalgebra ℂ L}
  [LinearOrder I] [DecidableEq K] (s : T ↪ I) (p : T ↪ K)

/-- The coefficient action in direction `i` increases the selected exponent by
one and preserves the label. -/
def Raises (i : I) (u v : (K → ℕ) × J) : Prop :=
  ∃ a : T, i = s a ∧ v.1 = u.1 + Pi.single (p a) 1 ∧ v.2 = u.2

namespace CochainFrame

variable (B : CochainFrame π t I K J)

private theorem step_iff (x y : KoszulIndex I K J) :
    Step s p x y ↔ ∃ i, i ∉ x.slots ∧ y.slots = insert i x.slots ∧
      Raises s p i (x.powers, x.label) (y.powers, y.label) := by
  constructor
  · rintro ⟨a, h, he, hf, hg⟩
    exact ⟨s a, h, he, a, rfl, hf, hg⟩
  · rintro ⟨_, h, he, a, rfl, hf, hg⟩
    exact ⟨a, h, he, hf, hg⟩

private theorem allowed_step
    (hw : ∀ a m j, B.η (m + Pi.single (p a) 1, j) = B.α (s a) + B.η (m, j))
    (x y : KoszulIndex I K J) (h : Step s p x y) : B.Allowed x ↔ B.Allowed y := by
  obtain ⟨a, hn, hs, he, hj⟩ := h
  unfold Allowed
  rw [hs, he, hj, hw, Finset.sum_insert hn, add_right_inj]

variable [Fintype I]

omit [DecidableEq K] in
private theorem compl_insert_iff (U W : Finset I) (i : I) :
    i ∉ Wᶜ ∧ Uᶜ = insert i Wᶜ ↔ i ∉ U ∧ W = insert i U := by
  constructor
  · rintro ⟨hn, he⟩
    have he' : insert i U = W := by
      simpa only [← he, compl_compl] using Finset.insert_compl_insert hn
    exact ⟨fun h => Finset.mem_compl.mp (he.symm ▸ Finset.mem_insert_self i Wᶜ) h, he'.symm⟩
  · rintro ⟨hn, rfl⟩
    exact ⟨fun h => Finset.mem_compl.mp h (Finset.mem_insert_self ..),
      (Finset.insert_compl_insert hn).symm⟩

private theorem dualAllowed_step
    (hw : ∀ a m j, B.η (m, j) = B.α (s a) + B.η (m + Pi.single (p a) 1, j))
    (x y : KoszulIndex I K J) (h : Step s p x y) : B.DualAllowed x ↔ B.DualAllowed y := by
  obtain ⟨a, hn, hs, he, hj⟩ := h
  obtain ⟨hn', hs'⟩ := (compl_insert_iff x.slots y.slots (s a)).mpr ⟨hn, hs⟩
  unfold DualAllowed
  rw [he, hj, hs', Finset.sum_insert hn', hw a x.powers x.label, add_right_inj]

variable [Fintype K] [Fintype T] [LinearOrder T]
  (hf : ∀ χ : t →ₗ[ℂ] ℂ, FiniteDimensional ℂ (lieHomWeightSpace π χ))

include hf in
/-- A multiplication rule for the degree-raising coefficient entries implies
vanishing below the number of multiplication directions. -/
theorem vanish_below
    (hw : ∀ a m j, B.η (m + Pi.single (p a) 1, j) = B.α (s a) + B.η (m, j))
    (hl : ∀ i (u v : (K → ℕ) × J), (∑ k, u.1 k) < ∑ k, v.1 k →
      (B.z.coord v (π (B.a i) (B.z u)) ≠ 0 ↔ Raises s p i u v))
    (n : ℕ) (hn : n < Fintype.card T) : Subsingleton (relativeLieAlgebraCohomology π t n) := by
  let (i : ℕ) := (B.level_dimension hf i).1
  let hfd (i : ℕ) := (cochain_weight_formula π t i B.b B.α B.hb hf).1
  refine subsingleton_of_koszul_bounds π t s p B.Allowed hfd n hn (B.level_dimension hf n).2 ?_
  intro i
  let := hfd (i + 1)
  refine bounds_of_leading s p B.Allowed (B.allowed_step s p hw) (cochainDifferential π t i)
    B.column B.row ?_
  intro x y hxy
  have hne : x.val.powers ≠ y.val.powers := by
    intro h
    simp only [degree, h, lt_self_iff_false] at hxy
  rw [B.entry_ne_zero x y hne, step_iff]
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => hl j _ _ hxy

include hf in
/-- The analogous multiplication rule on the transpose gives vanishing in
complementary degrees, including degrees above the dimension of the quotient. -/
theorem vanish_above
    (hw : ∀ a m j, B.η (m, j) = B.α (s a) + B.η (m + Pi.single (p a) 1, j))
    (hl : ∀ i (u v : (K → ℕ) × J), (∑ k, u.1 k) < ∑ k, v.1 k →
      (B.z.coord u (π (B.a i) (B.z v)) ≠ 0 ↔ Raises s p i u v))
    (n : ℕ) (hn : Fintype.card I < n + Fintype.card T) :
    Subsingleton (relativeLieAlgebraCohomology π t n) := by
  let hfd (i : ℕ) := (cochain_weight_formula π t i B.b B.α B.hb hf).1
  by_cases hn' : Fintype.card I < n
  · let := hfd n
    apply subsingleton_of_rank_bound
    have hz : IsEmpty (Level B.Allowed n) := ⟨fun x =>
      hn'.not_ge (x.property.2 ▸ Finset.card_le_univ x.val.slots)⟩
    rw [(B.level_dimension hf n).2, Nat.card_of_isEmpty]
    exact Nat.zero_le _
  have he : n + (Fintype.card I - n) = Fintype.card I := by omega
  obtain ⟨_, hd⟩ := B.dual_level_dimension hf he
  have hT := Fintype.card_le_of_injective s s.injective
  refine subsingleton_of_dual_koszul_bounds π t s p B.DualAllowed hfd _ n _
    (by omega) he (by omega) hd ?_
  intro i r hir
  have hir' : i + (r + 1) = Fintype.card I := by omega
  let := (B.dual_level_dimension hf hir).1
  let := (B.dual_level_dimension hf hir').1
  let := hfd i
  refine bounds_of_leading s p B.DualAllowed (B.dualAllowed_step s p hw)
    (cochainDifferential π t i).dualMap (fun x => B.row (B.complementEquiv hir x))
    (fun y => Dual.eval ℂ _ (B.column (B.complementEquiv hir' y))) ?_
  intro x y hxy
  have hne : y.val.powers ≠ x.val.powers := by
    intro h
    simp only [degree, h, lt_self_iff_false] at hxy
  rw [Dual.eval_apply, LinearMap.dualMap_apply, B.entry_ne_zero _ _ hne, step_iff]
  apply exists_congr
  intro j
  rw [← and_assoc, ← and_assoc]
  exact and_congr (compl_insert_iff x.val.slots y.val.slots j) (hl j _ _ hxy)

end CochainFrame

end Langlands.RealReductive.Zuckerman
