import Langlands.LinearAlgebra.LieExtremalFiveCycle
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.NormNum

/-! # Constructing a commuting conjugate from extremal identities -/

namespace Langlands.Lie

universe u v

variable {k : Type u} {L : Type v} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]

omit [CharZero k] in
private theorem extremal_repeat_eq_of_zero {x y : L} {c : L →ₗ[k] k}
    (hx : ∀ z, ⁅x, ⁅x, z⁆⁆ = c z • x) (hxy : c y = 0) (z : L) :
    (2 : k) • ⁅x, ⁅y, ⁅x, z⁆⁆⁆ = -(c z • ⁅x, y⁆) + c ⁅y, z⁆ • x := by
  have h := extremal_bracket_triple hx y z
  rw [← lie_skew z x, lie_neg, lie_neg, smul_neg, hxy, zero_smul, add_zero] at h
  apply neg_injective
  rw [h]
  abel

/-- The bracket of two extremal elements paired to zero is extremal. -/
theorem isExtremal_bracket_of_zero {x y : L} {c d : L →ₗ[k] k}
    (hx : ∀ z, ⁅x, ⁅x, z⁆⁆ = c z • x) (hy : ∀ z, ⁅y, ⁅y, z⁆⁆ = d z • y)
    (hxy : c y = 0) (hyx : d x = 0) : IsExtremal k ⁅x, y⁆ := by
  let u := ⁅x, y⁆
  let c' := (2 : k)⁻¹ • (c.comp (LieAlgebra.ad k L y) - d.comp (LieAlgebra.ad k L x))
  refine ⟨c', fun z => ?_⟩
  have h2 : (2 : k) ≠ 0 := by norm_num
  have hfirst : (2 : k) • ⁅x, ⁅y, ⁅x, ⁅y, z⁆⁆⁆⁆ = -(c ⁅y, z⁆ • u) := by
    rw [extremal_repeat_eq_of_zero hx hxy, hy z, map_smul, hxy, smul_zero, zero_smul, add_zero]
  have hlast : (2 : k) • ⁅y, ⁅x, ⁅y, ⁅x, z⁆⁆⁆⁆ = d ⁅x, z⁆ • u := by
    rw [extremal_repeat_eq_of_zero hy hyx, hx z, map_smul, hyx, smul_zero, zero_smul, add_zero,
      ← lie_skew y x, smul_neg, neg_neg]
  have hbracket : ⁅u, ⁅u, z⁆⁆ =
      ⁅x, ⁅y, ⁅x, ⁅y, z⁆⁆⁆⁆ - ⁅x, ⁅y, ⁅y, ⁅x, z⁆⁆⁆⁆ -
        ⁅y, ⁅x, ⁅x, ⁅y, z⁆⁆⁆⁆ + ⁅y, ⁅x, ⁅y, ⁅x, z⁆⁆⁆⁆ := by
    change ⁅⁅x, y⁆, ⁅⁅x, y⁆, z⁆⁆ = _
    rw [lie_lie x y ⁅⁅x, y⁆, z⁆, lie_lie x y z]
    simp only [lie_sub]
    abel
  apply smul_right_injective L h2
  change (2 : k) • ⁅u, ⁅u, z⁆⁆ = (2 : k) • (((2 : k)⁻¹ * (c ⁅y, z⁆ - d ⁅x, z⁆)) • u)
  rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul, sub_smul, hbracket,
    smul_add, smul_sub, smul_sub, hfirst, hlast, hy ⁅x, z⁆, hx ⁅y, z⁆,
    lie_smul, lie_smul, ← lie_skew y x, smul_neg, smul_neg,
    two_smul k (c ⁅y, z⁆ • u), two_smul k (d ⁅x, z⁆ • u)]
  abel

/-- Two vanishing extremal coefficients suffice to produce a nonzero extremal element
commuting with its image under a bracket-preserving bijection. -/
def ExtremalCommutingConjugateStatement : Prop :=
  ∀ (k : Type u) (L : Type v) [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    (σ : L ≃ L), (∀ a b, σ ⁅a, b⁆ = ⁅σ a, σ b⁆) →
    ∀ (y : L) (c d : L →ₗ[k] k), y ≠ 0 →
      (∀ z, ⁅y, ⁅y, z⁆⁆ = c z • y) → (∀ z, ⁅σ y, ⁅σ y, z⁆⁆ = d z • σ y) →
      c (σ y) = 0 → d ⁅y, σ (σ y)⁆ = 0 → ∃ x : L, x ≠ 0 ∧ IsExtremal k x ∧ ⁅x, σ x⁆ = 0

theorem extremalCommutingConjugate : ExtremalCommutingConjugateStatement.{u, v} := by
  intro k L _ _ _ _ σ hσ y c d hy0 hy hσy hpair htriple
  by_cases hzero : ⁅y, σ y⁆ = 0
  · exact ⟨y, hy0, ⟨c, hy⟩, hzero⟩
  have hσ0 : σ 0 = 0 := by simpa only [lie_self] using hσ y y
  have hσy0 : σ y ≠ 0 := fun h => hy0 (σ.injective (h.trans hσ0.symm))
  have hd : d y = 0 := (extremal_functional_symm hy0 hσy0 hy hσy).symm.trans hpair
  have hd' : d (σ (σ y)) = 0 := by
    apply (smul_eq_zero_iff_left hσy0).mp
    rw [← hσy, ← hσ y (σ y), ← hσ y ⁅y, σ y⁆,
      hy (σ y), hpair, zero_smul, hσ0]
  refine ⟨⁅y, σ y⁆, hzero, isExtremal_bracket_of_zero hy hσy hpair hd, ?_⟩
  have h := extremal_bracket_pair hσy y (σ (σ y))
  rw [hd, hd', htriple, zero_smul, zero_smul, zero_smul, sub_zero, sub_zero,
    ← hσ y (σ y), ← lie_skew (σ y) y, lie_neg, lie_skew] at h
  exact (smul_eq_zero_iff_right (show (2 : k) ≠ 0 by norm_num)).mp h

/-- Reindexing a five-term orbit by its even powers gives the cyclic commutation
relations when the first conjugate commutes with the original element. -/
theorem extremalOrbitDimension_of_commuting_conjugate
    (σ : Equiv.Perm L) (hσ : ∀ a b, σ ⁅a, b⁆ = ⁅σ a, σ b⁆) (h5 : σ ^ 5 = 1)
    (x : L) (hx : ∀ i : Fin 5, IsExtremal k ((σ ^ i.val) x)) (hc : ⁅x, σ x⁆ = 0) :
    let A := LieSubalgebra.lieSpan k L (Set.range fun i : Fin 5 => (σ ^ i.val) x)
    FiniteDimensional k A ∧ Module.finrank k A ≤ 25 := by
  let p (i : ℕ) := (σ ^ i) x
  have h0 : p 0 = x := by simp only [p, pow_zero, Equiv.Perm.one_apply]
  have h1 : p 1 = σ x := by simp only [p, pow_one]
  have hwrap : p 5 = p 0 := by rw [h0]; simp only [p, h5, Equiv.Perm.one_apply]
  have hs (i : ℕ) : σ (p i) = p (i + 1) := by
    rw [show p (i + 1) = (σ ^ (i + 1)) x from rfl, pow_succ', Equiv.Perm.mul_apply]
  have hσ0 : σ 0 = 0 := by simpa only [lie_self] using hσ x x
  have hstep (i : ℕ) : ⁅p i, p (i + 1)⁆ = 0 := by
    induction i with
    | zero => rw [h0, h1]; exact hc
    | succ i ih => simpa only [hσ, hs, hσ0] using congrArg σ ih
  have hrev (i : ℕ) : ⁅p (i + 1), p i⁆ = 0 := by
    rw [← lie_skew, hstep, neg_zero]
  have hlast : ⁅p 4, p 0⁆ = 0 := by rw [← hwrap]; exact hstep 4
  have hlast_rev : ⁅p 0, p 4⁆ = 0 := by rw [← lie_skew, hlast, neg_zero]
  let t : Fin 5 → L := fun i => p i.val
  let r : Fin 5 ≃ Fin 5 := {
    toFun := fun i => 2 * i
    invFun := fun i => 3 * i
    left_inv := by intro i; fin_cases i <;> decide
    right_inv := by intro i; fin_cases i <;> decide }
  have hcomm (i j : Fin 5) (hij : i ≠ j + 1) (hji : j ≠ i + 1) :
      ⁅(t ∘ r) i, (t ∘ r) j⁆ = 0 := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact (hji rfl).elim
      | exact lie_self _
      | exact hlast
      | exact hlast_rev
      | exact hstep 0
      | exact hstep 1
      | exact hstep 2
      | exact hstep 3
      | exact hrev 0
      | exact hrev 1
      | exact hrev 2
      | exact hrev 3
  have hdim := extremalFiveCycleDimension k L (t ∘ r) (fun i => hx (r i)) hcomm
  rw [r.surjective.range_comp] at hdim
  exact hdim

end Langlands.Lie
