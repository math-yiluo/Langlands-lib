import Langlands.Covering.KazhdanPatterson.KPComplexSimpleNormalization
import Langlands.Group.GL.PermutationInversionComposition

/-! # The reciprocal complex gamma product for an intertwining integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean Set

variable {r : ℕ}

/-- Multiply the reciprocal root-power Hecke gamma factors over the inversions of `w⁻¹`
in the input coordinates `i < j`, `w j < w i`. -/
def kpComplexIntertwiningGammaProduct (n : ℕ) (w : Equiv.Perm (Fin r))
    (k : Fin r → ℤ) (s : Fin r → ℂ) : ℂ :=
  ∏ p ∈ permutationInversions r w, gammaComplex.denominator
    (complexSimpleGammaArgument n (k p.2 - k p.1) (s p.1 - s p.2))

/-- The strip of the complex intertwiner specified in input root coordinates. -/
def kpComplexIntertwiningStrip (n : ℕ) (w : Equiv.Perm (Fin r)) : Set (Fin r → ℂ) :=
  {s | ∀ p ∈ permutationInversions r w, -1 < (n : ℝ) * (s p.1 - s p.2).re}

private theorem complexInversions_one : permutationInversions r (1 : Equiv.Perm (Fin r)) = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_permutationInversions_iff, Equiv.Perm.one_apply, Finset.notMem_empty,
    iff_false]
  exact fun h => lt_asymm h.1 h.2

private theorem complexInversions_swap {i j : Fin r} (hij : j.val = i.val + 1) :
    permutationInversions r (Equiv.swap i j) = {(i, j)} := by
  have hlt : i < j := Fin.lt_def.mpr (by omega)
  ext ⟨a, b⟩
  rw [mem_permutationInversions_iff, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    have hp : (a, b) ∈ reversedPairs (simpleReflection i j) :=
      (mem_reversedPairs_of_lt h.1).2 h.2
    rcases (mem_reversedPairs_simpleReflection hij.symm).mp hp with h₁ | h₂
    · exact h₁
    · rw [h₂.1, h₂.2] at h
      exact (lt_asymm hlt h.1).elim
  · rintro ⟨rfl, rfl⟩
    exact ⟨hlt, by simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using hlt⟩

@[simp]
theorem kpComplexIntertwiningGammaProduct_one (n : ℕ) (k : Fin r → ℤ) (s : Fin r → ℂ) :
    kpComplexIntertwiningGammaProduct n 1 k s = 1 := by
  simp [kpComplexIntertwiningGammaProduct, complexInversions_one]

theorem kpComplexIntertwiningGammaProduct_swap (n : ℕ) (k : Fin r → ℤ) (s : Fin r → ℂ)
    {i j : Fin r} (hij : j.val = i.val + 1) :
    kpComplexIntertwiningGammaProduct n (Equiv.swap i j) k s =
      gammaComplex.denominator (complexSimpleGammaArgument n (k j - k i) (s i - s j)) := by
  simp [kpComplexIntertwiningGammaProduct, complexInversions_swap hij]

theorem kpComplexIntertwiningGammaProduct_mul {u v : Equiv.Perm (Fin r)}
    (h : permutationInversionCount r (u * v) =
      permutationInversionCount r u + permutationInversionCount r v)
    (n : ℕ) (k : Fin r → ℤ) (s : Fin r → ℂ) :
    kpComplexIntertwiningGammaProduct n (u * v) k s =
      kpComplexIntertwiningGammaProduct n u (k ∘ v.symm) (s ∘ v.symm) *
        kpComplexIntertwiningGammaProduct n v k s := by
  unfold kpComplexIntertwiningGammaProduct
  rw [prod_permutationInversions_mul_of_length_additive u v h, mul_comm]
  rfl

theorem mem_kpComplexIntertwiningStrip_swap (n : ℕ) {i j : Fin r} (hij : j.val = i.val + 1)
    (s : Fin r → ℂ) :
    s ∈ kpComplexIntertwiningStrip n (Equiv.swap i j) ↔ -1 < (n : ℝ) * (s i - s j).re := by
  simp [kpComplexIntertwiningStrip, complexInversions_swap hij]

theorem mem_kpComplexIntertwiningStrip_mul {u v : Equiv.Perm (Fin r)}
    (h : permutationInversionCount r (u * v) =
      permutationInversionCount r u + permutationInversionCount r v)
    (n : ℕ) (s : Fin r → ℂ) :
    s ∈ kpComplexIntertwiningStrip n (u * v) ↔
      s ∈ kpComplexIntertwiningStrip n v ∧ s ∘ v.symm ∈ kpComplexIntertwiningStrip n u := by
  have hset := (permutationInversions_mul_of_length_additive u v h).1
  change (∀ p ∈ permutationInversions r (u * v), _) ↔ _
  rw [hset]
  constructor
  · intro hs
    refine ⟨fun p hp => hs p (Finset.mem_union.mpr (Or.inl hp)), ?_⟩
    intro p hp
    exact hs _ (Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨p, hp, rfl⟩)))
  · rintro ⟨hv, hu⟩ p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hv p hp
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      exact hu q hq

end Langlands.KazhdanPatterson
