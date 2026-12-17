import Langlands.Endoscopy.Generic.Component
import Langlands.Representation.IrreducibleLine
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Recovering the generic member by character orthogonality -/

namespace Langlands.Endoscopy.Generic

universe i s v w

open scoped Classical

/-- Test the difference between the selected character sum and the trivial character
against an irreducible. Only the identity contributes to the scalar product. -/
private theorem coefficient_difference {I : Type i} [Fintype I]
    {S : Type s} [Group S] [Fintype S] [Invertible (Nat.card S : ℂ)]
    {V : I → Type v} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    [∀ a, FiniteDimensional ℂ (V a)] (ρ : ∀ a, Representation ℂ S (V a))
    [∀ a, (ρ a).IsIrreducible] {generic : I → Prop}
    (hoff : OffIdentity generic (fun a => (ρ a).character))
    (τ : Representation ℂ S ℂ) [τ.IsIrreducible] (ht : ∀ x, τ.character x = 1)
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ S W) [σ.IsIrreducible] :
    (∑ a, indicator (generic a) * indicator (Nonempty (σ.Equiv (ρ a)))) -
        indicator (Nonempty (σ.Equiv τ)) =
      (Nat.card S : ℂ)⁻¹ * ((∑ a, indicator (generic a) * (ρ a).character 1) - 1) *
        σ.character 1 := by
  let F (x : S) := ∑ a, indicator (generic a) * (ρ a).character x
  have hsum : (∑ x : S, (F x - τ.character x) * σ.character x⁻¹) =
      (F 1 - 1) * σ.character 1 := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _), ht, inv_one]
    intro x _ hx
    rw [show F x = 1 from hoff x hx, ht, sub_self, zero_mul]
  have hF : (Nat.card S : ℂ)⁻¹ * (∑ x : S, F x * σ.character x⁻¹) =
      ∑ a, indicator (generic a) * indicator (Nonempty (σ.Equiv (ρ a))) := by
    simp only [F, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, mul_left_comm, Representation.char_orthonormal]
    rfl
  rw [← hF, mul_assoc _ (F 1 - 1), ← hsum]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Representation.char_orthonormal]
  rfl

/-- The off-identity relation singles out the generic member with trivial pairing. -/
theorem component : ComponentStatement.{i,s,v} := by
  intro I _ S _ _ V _ _ _ ρ _ hinj hcard generic hoff
  have hn : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hn
  let τ := Representation.trivial ℂ S ℂ
  have : τ.IsIrreducible := τ.isIrreducible_of_complex_finrank_eq_one (by simp)
  have ht (x : S) : τ.character x = 1 := by
    change LinearMap.trace ℂ ℂ 1 = 1
    simp
  let k := (Nat.card S : ℂ)⁻¹ * ((∑ a, indicator (generic a) * (ρ a).character 1) - 1)
  -- Injectivity makes the coefficient at a packet label its indicator.
  have hcoeff (b : I) : indicator (generic b) - indicator (Nonempty ((ρ b).Equiv τ)) =
      k * (ρ b).character 1 := by
    have h := coefficient_difference ρ hoff τ ht (ρ b)
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)] at h
    · have he : Nonempty ((ρ b).Equiv (ρ b)) := ⟨Representation.Equiv.refl _⟩
      simpa only [k, indicator, ite_eq_left he, mul_one] using h
    · intro a _ hab
      have he : ¬Nonempty ((ρ b).Equiv (ρ a)) := fun e => hab (hinj b a e).symm
      simp [indicator, he]
  -- If the trivial character is absent, its coefficient forces k = -1.
  have hex : ∃ a, generic a ∧ Nonempty (τ.Equiv (ρ a)) := by
    by_contra hnone
    have hk : k = -1 := by
      have h := coefficient_difference ρ hoff τ ht τ
      have he : Nonempty (τ.Equiv τ) := ⟨Representation.Equiv.refl _⟩
      rw [Finset.sum_eq_zero, ht, mul_one] at h
      · simpa only [k, indicator, ite_eq_left he, zero_sub] using h.symm
      · intro a _
        by_cases ha : generic a
        · have he' : ¬Nonempty (τ.Equiv (ρ a)) := fun e => hnone ⟨a, ha, e⟩
          simp [indicator, he']
        · simp [indicator, ha]
    -- A nontrivial label would then have coefficient minus its positive degree.
    have hall (b : I) : Nonempty ((ρ b).Equiv τ) := by
      by_contra hb
      have h := hcoeff b
      rw [hk, neg_one_mul, Representation.char_one] at h
      have hzero : (↑((if generic b then 1 else 0 : ℕ) + Module.finrank ℂ (V b)) : ℂ) = 0 := by
        rw [Nat.cast_add, ← eq_neg_iff_add_eq_zero]
        simpa [indicator, hb, apply_ite Nat.cast] using h
      have : Nontrivial (V b) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ S) (ρ b).asModule
      exact Module.finrank_pos.ne' (Nat.add_eq_zero_iff.mp (Nat.cast_eq_zero.mp hzero)).2
    obtain ⟨a, b, hab⟩ := (Fintype.one_lt_card_iff_nontrivial.mp hcard).exists_pair_ne
    exact hab (hinj a b ⟨(hall a).some.trans (hall b).some.symm⟩)
  obtain ⟨a, ha, ⟨e⟩⟩ := hex
  have hchar : ∀ x, (ρ a).character x = 1 := by
    rw [← Representation.char_iso e]
    exact ht
  have hk : k = 0 := by
    have he : Nonempty ((ρ a).Equiv τ) := ⟨e.symm⟩
    simpa [indicator, ha, he, hchar] using (hcoeff a).symm
  refine ⟨a, ha, ?_, hchar⟩
  intro b hb
  have he : Nonempty ((ρ b).Equiv τ) := by
    by_contra h
    simpa [indicator, hb, h, hk] using hcoeff b
  exact hinj b a ⟨he.some.trans e⟩

end Langlands.Endoscopy.Generic
