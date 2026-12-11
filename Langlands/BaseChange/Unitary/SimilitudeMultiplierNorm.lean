import Langlands.BaseChange.Unitary.SimilitudeMultiplierImage

/-! # Norms of the multipliers of unramified unitary similitudes

For an unramified similitude datum with cyclic scalar algebra `L / F` of degree `d` and
generator `σ`, the generator acts on the extended coefficients by `ρ`. If the scalar of
`t ∈ Lˣ` is a coefficient norm `m · m̄`, then `μ = ∏_{k < d} ρ^k(m)` is fixed by `ρ`, hence a
base coefficient, and `μ · μ̄` is the scalar of `∏_{k < d} σ^k(t) = N_{L/F}(t)`. So the scalar
norm maps the norm image of the upper similitude group into that of the base group. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

theorem coefficientAction_pow_scalar (D : UnramifiedSimilitudeDatum F n) (k : ℕ)
    (s : D.extension.L) :
    (D.coefficientAction ^ k) (D.upper.scalar s) = D.upper.scalar ((D.generator ^ k) s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', RingAut.mul_apply, AlgEquiv.mul_apply, ih,
      D.coefficientAction_scalar]

theorem coefficientAction_pow_conj (D : UnramifiedSimilitudeDatum F n) (k : ℕ)
    (x : D.upper.M) :
    (D.coefficientAction ^ k) (D.upper.unitary.coefficientConjugation x) =
      D.upper.unitary.coefficientConjugation ((D.coefficientAction ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', RingAut.mul_apply, RingAut.mul_apply, ih, D.coefficientAction_conj]

/-- The product of the translates of a coefficient under the powers of the generator is
fixed by the generator. -/
theorem coefficientAction_prod_powers (D : UnramifiedSimilitudeDatum F n) (x : D.upper.M) :
    D.coefficientAction (∏ k ∈ Finset.range D.degree, (D.coefficientAction ^ k) x) =
      ∏ k ∈ Finset.range D.degree, (D.coefficientAction ^ k) x := by
  obtain ⟨d, hd⟩ : ∃ d, D.degree = d + 1 := Nat.exists_eq_succ_of_ne_zero D.cyclic.pos.ne'
  have hper : (D.coefficientAction ^ (d + 1)) x = x := by
    rw [← hd, D.coefficientAction_period, RingAut.one_apply]
  rw [map_prod, hd]
  calc ∏ k ∈ Finset.range (d + 1), D.coefficientAction ((D.coefficientAction ^ k) x) =
      ∏ k ∈ Finset.range (d + 1), (D.coefficientAction ^ (k + 1)) x :=
        Finset.prod_congr rfl fun k _ => by rw [pow_succ', RingAut.mul_apply]
    _ = (∏ k ∈ Finset.range d, (D.coefficientAction ^ (k + 1)) x) * x := by
        rw [Finset.prod_range_succ, hper]
    _ = ∏ k ∈ Finset.range (d + 1), (D.coefficientAction ^ k) x := by
        rw [Finset.prod_range_succ', pow_zero, RingAut.one_apply]

/-- The scalar norm maps the norm image of the upper similitude group into the norm image
of the base similitude group. -/
theorem scalarNorm_mem_normImage (D : UnramifiedSimilitudeDatum F n) (t : D.extension.Lˣ)
    (ht : t ∈ D.upper.normImage) : D.scalarNorm t ∈ D.base.normImage := by
  obtain ⟨m, hm⟩ := (D.upper.mem_normImage_iff t).1 ht
  let P : D.upper.M → D.upper.M := fun x =>
    ∏ k ∈ Finset.range D.degree, (D.coefficientAction ^ k) x
  have hPmul (x y : D.upper.M) : P (x * y) = P x * P y := by
    simp only [P, map_mul, Finset.prod_mul_distrib]
  have hP1 : P 1 = 1 := by simp only [P, map_one, Finset.prod_const_one]
  obtain ⟨μ, hμ⟩ := (D.coefficientAction_fixed (P m)).1 (D.coefficientAction_prod_powers m)
  obtain ⟨ν, hν⟩ :=
    (D.coefficientAction_fixed (P ↑m⁻¹)).1 (D.coefficientAction_prod_powers ↑m⁻¹)
  have hinj := D.coefficientExtend_closed.injective
  have hμν : μ * ν = 1 :=
    hinj (by rw [map_mul, hμ, hν, ← hPmul, Units.mul_inv, hP1, map_one])
  have hconj : D.upper.unitary.coefficientConjugation (P m) =
      P (D.upper.unitary.coefficientConjugation m) := by
    simp only [P, map_prod, D.coefficientAction_pow_conj]
  have hnorm : P m * D.upper.unitary.coefficientConjugation (P m) =
      D.coefficientExtend (D.base.scalar (Algebra.norm F (t : D.extension.L))) := by
    rw [hconj, ← hPmul, hm, D.coefficientExtend_scalar,
      ← D.cyclic.prod_powers_eq_algebraMap_norm, map_prod]
    simp only [P, D.coefficientAction_pow_scalar]
  refine (D.base.mem_normImage_iff _).2 ⟨⟨μ, ν, hμν, by rw [mul_comm, hμν]⟩, hinj ?_⟩
  change D.coefficientExtend (μ * D.base.unitary.coefficientConjugation μ) = _
  rw [map_mul, D.coefficientExtend_conj, hμ]
  exact hnorm

/-- The scalar norm maps multipliers of the upper similitude group to multipliers of the
base similitude group. -/
theorem scalarNorm_mem_range_multiplier (D : UnramifiedSimilitudeDatum F n)
    (t : D.extension.Lˣ) (ht : t ∈ D.upper.multiplier.range) :
    D.scalarNorm t ∈ D.base.multiplier.range := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [D.base.range_multiplier_eq_top_of_even hn]
    exact Subgroup.mem_top _
  · rw [D.upper.range_multiplier_eq_normImage_of_odd hn] at ht
    rw [D.base.range_multiplier_eq_normImage_of_odd hn]
    exact D.scalarNorm_mem_normImage t ht

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
