import Mathlib.Algebra.Module.Lattice
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Localization.Integer

/-! # A common power-of-prime bound for two p-adic lattices -/

noncomputable section

open Module

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands

variable (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
  (L M : Submodule ℤ_[p] V)

private theorem exists_pow_smul_mem_of_fg (hL : L.FG) [Submodule.IsLattice ℚ_[p] M] :
    ∃ k : ℕ, ∀ x ∈ L, ((p : ℤ_[p]) ^ k) • x ∈ M := by
  classical
  let b := Module.finBasis ℤ_[p] M
  let bQ := b.extendOfIsLattice ℚ_[p]
  obtain ⟨s, hs⟩ := hL
  let f (z : {x // x ∈ s} × Fin (Module.finrank ℤ_[p] M)) :=
    bQ.repr (z.1 : V) z.2
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ_[p]) f
  have hgen (x : V) (hx : x ∈ s) : (d : ℤ_[p]) • x ∈ M := by
    rw [← bQ.sum_repr ((d : ℤ_[p]) • x)]
    refine M.sum_mem (fun j _ => ?_)
    obtain ⟨c, hc⟩ := hd (⟨x, hx⟩, j)
    change algebraMap ℤ_[p] ℚ_[p] c = (d : ℤ_[p]) • bQ.repr x j at hc
    have he := bQ.repr.map_smul_of_tower (d : ℤ_[p]) x
    change bQ.repr ((d : ℤ_[p]) • x) = (d : ℤ_[p]) • bQ.repr x at he
    rw [he, Finsupp.smul_apply, ← hc, Module.Basis.extendOfIsLattice_apply, algebraMap_smul]
    exact M.smul_mem c (b j).property
  have hmul (x : V) (hx : x ∈ L) : (d : ℤ_[p]) • x ∈ M := by
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hgen x hx
    | zero => rw [smul_zero]; exact M.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact M.add_mem hx hy
    | smul a x _ hx => rw [smul_comm (d : ℤ_[p]) a x]; exact M.smul_mem a hx
  have hd0 : (d : ℤ_[p]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
  refine ⟨(d : ℤ_[p]).valuation, fun x hx => ?_⟩
  let u := PadicInt.unitCoeff hd0
  have he : (↑u⁻¹ : ℤ_[p]) * (d : ℤ_[p]) = (p : ℤ_[p]) ^ (d : ℤ_[p]).valuation := calc
    _ = (↑u⁻¹ : ℤ_[p]) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ (d : ℤ_[p]).valuation) :=
      congrArg ((↑u⁻¹ : ℤ_[p]) * ·) (PadicInt.unitCoeff_spec hd0)
    _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have h := M.smul_mem (↑u⁻¹ : ℤ_[p]) (hmul x hx)
  rwa [smul_smul, he] at h

variable [Submodule.IsLattice ℚ_[p] L] [Submodule.IsLattice ℚ_[p] M]

/-- Two finitely generated spanning lattices in a `p`-adic vector space
each carry a common power of `p` times the other lattice. -/
theorem exists_padicLatticeBound :
    ∃ k : ℕ, (∀ x ∈ L, (p ^ k : ℕ) • x ∈ M) ∧ (∀ x ∈ M, (p ^ k : ℕ) • x ∈ L) := by
  obtain ⟨k, hk⟩ := exists_pow_smul_mem_of_fg p L M (Submodule.IsLattice.fg (A := ℚ_[p]))
  obtain ⟨l, hl⟩ := exists_pow_smul_mem_of_fg p M L (Submodule.IsLattice.fg (A := ℚ_[p]))
  refine ⟨k + l, ?_, ?_⟩
  · intro x hx
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, add_comm k l, pow_add, mul_smul]
    exact M.smul_mem _ (hk x hx)
  · intro x hx
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, pow_add, mul_smul]
    exact L.smul_mem _ (hl x hx)

/-- An exponent for a common power-of-`p` commensurability bound. -/
def padicLatticeBound : ℕ := (exists_padicLatticeBound p L M).choose

theorem padicLatticeBound_spec :
    (∀ x ∈ L, (p ^ padicLatticeBound p L M : ℕ) • x ∈ M) ∧
      (∀ x ∈ M, (p ^ padicLatticeBound p L M : ℕ) • x ∈ L) :=
  (exists_padicLatticeBound p L M).choose_spec

end Langlands
