import Langlands.Algebra.RootValuation.TwistedPolynomial

/-! # Polynomial descent by rotation of the ramified parameter -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RootValuation

open Module AffineJet MvPolynomial

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {w : V ≃ₗ[k] V} {ζ : k} {ℓ n : ℕ}

private theorem rotate_constant (a c : k) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext r
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split
  · subst r
    simp
  · exact mul_zero _

private theorem descend_series (hℓ : ℓ ≠ 0) (hζ : IsPrimitiveRoot ζ ℓ)
    (p : PowerSeries k) (hp : PowerSeries.rescale ζ p = p) :
    p ∈ Set.range (PowerSeries.expand ℓ hℓ).toRingHom := by
  refine ⟨PowerSeries.mk (fun m => PowerSeries.coeff (ℓ * m) p), ?_⟩
  change PowerSeries.expand ℓ hℓ _ = p
  ext r
  by_cases hr : ℓ ∣ r
  · obtain ⟨m, rfl⟩ := hr
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hr]
    by_contra hc
    have he := congrArg (PowerSeries.coeff r) hp
    rw [PowerSeries.coeff_rescale] at he
    exact hr (hζ.dvd_of_pow_eq_one r (mul_right_cancel₀ (Ne.symm hc)
      (he.trans (one_mul _).symm)))

private theorem descend_polynomial (hℓ : ℓ ≠ 0) (hζ : IsPrimitiveRoot ζ ℓ)
    (p : MvPolynomial (Fin n) (PowerSeries k))
    (hp : map (PowerSeries.rescale ζ) p = p) :
    p ∈ Set.range (map (PowerSeries.expand ℓ hℓ).toRingHom) := by
  classical
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨d, _, rfl⟩ := mem_coeffs_iff.mp hc
  apply descend_series hℓ hζ
  rw [← coeff_map, hp]

private theorem expand_injective (hℓ : ℓ ≠ 0) :
    Function.Injective (PowerSeries.expand (R := k) ℓ hℓ).toRingHom := by
  intro p q h
  change PowerSeries.expand ℓ hℓ p = PowerSeries.expand ℓ hℓ q at h
  ext r
  simpa only [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (ℓ * r)) h

variable (E : TwistedBasis w ζ ℓ n) (B : Basis (Fin n) k V)

/-- Multiplication by the matrix of `w` cancels rotation in each column. -/
private theorem rotate_column (j a : Fin n) :
    ∑ b, PowerSeries.C (B.repr (w (B b)) j) *
        PowerSeries.rescale ζ (E.matrix B b a) = E.matrix B j a := by
  have hw : ζ ^ (E.shift a).val • w (E.basis a) = E.basis a := by
    exact sub_eq_zero.mp (show ζ ^ (E.shift a).val • w (E.basis a) - E.basis a = 0
      from E.eigen a)
  have hc : (∑ b, B.repr (w (B b)) j *
      (B.repr (E.basis a) b * ζ ^ (E.shift a).val)) = B.repr (E.basis a) j := by
    conv_rhs => rw [← hw, ← B.sum_repr (E.basis a)]
    simp only [map_sum, map_smul, Finset.smul_sum, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro b _
    simp only [mul_comm, mul_left_comm]
  simp only [TwistedBasis.matrix, Matrix.of_apply, map_mul, rotate_constant, map_pow,
    PowerSeries.rescale_X, mul_pow, ← mul_assoc]
  simp only [← map_pow, ← map_mul, ← Finset.sum_mul, ← map_sum, mul_assoc, hc]

private def twistForm (j : Fin n) : MvPolynomial (Fin n) (PowerSeries k) :=
  ∑ a, C (E.matrix B j a) * X a

private theorem rotate_form (j : Fin n) :
    eval₂Hom (C.comp PowerSeries.C)
        (fun b => map (PowerSeries.rescale ζ) (twistForm E B b))
        (∑ b, C (B.repr (w (B b)) j) * X b) = twistForm E B j := by
  simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', RingHom.comp_apply, twistForm,
    map_C, map_X, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul, ← rotate_column E B j a, map_sum]
  simp only [map_mul]

private theorem rotate_twist {f : Fin n → MvPolynomial (Fin n) k}
    (hf : InvariantInBasis B w f) (i : Fin n) :
    map (PowerSeries.rescale ζ) (eval₂ (C.comp PowerSeries.C) (twistForm E B) (f i)) =
      eval₂ (C.comp PowerSeries.C) (twistForm E B) (f i) := by
  have h := congrArg (eval₂Hom (C.comp PowerSeries.C)
    (fun b => map (PowerSeries.rescale ζ) (twistForm E B b))) (hf i)
  rw [eval₂Hom_bind₁] at h
  simp only [rotate_form] at h
  rw [hom_eval₂]
  have hc : (map (σ := Fin n) (PowerSeries.rescale ζ)).comp (C.comp PowerSeries.C) =
      C.comp PowerSeries.C := by
    ext c
    simp only [RingHom.comp_apply, map_C, rotate_constant]
  rw [hc]
  exact h.symm

/-- A shifted expansion selects a single residue class of exponents. -/
private theorem coeff_shift_expand (hℓ : 0 < ℓ) (s : Fin ℓ) (p : PowerSeries k) (r : ℕ) :
    PowerSeries.coeff r (PowerSeries.X ^ s.val * PowerSeries.expand ℓ hℓ.ne' p) =
      if s.val = r % ℓ then PowerSeries.coeff (r / ℓ) p else 0 := by
  by_cases hs : s.val = r % ℓ
  · rw [ite_eq_left hs]
    conv_lhs => rw [← Nat.mod_add_div r ℓ, ← hs, Nat.add_comm]
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_expand_mul]
  · rw [ite_eq_right hs, PowerSeries.coeff_X_pow_mul']
    split
    · apply PowerSeries.coeff_expand_of_not_dvd
      rintro ⟨m, hm⟩
      have hr : r = s.val + ℓ * m := by omega
      apply hs
      rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
    · rfl

private theorem eval_twistForm (x : Fin n → PowerSeries k) (j : Fin n) :
    eval ((PowerSeries.expand ℓ E.period_pos.ne').toRingHom ∘ x) (twistForm E B j) =
      seriesCoordinates B (E.expand x) j := by
  ext r
  simp only [twistForm, map_sum, map_mul, eval_C, eval_X, Function.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, TwistedBasis.matrix, Matrix.of_apply,
    mul_assoc, PowerSeries.coeff_C_mul, seriesCoordinates,
    PowerSeries.coeff_mk, TwistedBasis.expand, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [coeff_shift_expand E.period_pos (E.shift a)]
  split <;> simp [mul_comm]

/-- Invariant polynomials descend uniquely under the twisted substitution,
and their values commute with expansion of arcs. -/
theorem twistedPolynomial : TwistedPolynomialStatement := by
  intro k V _ _ _ w ζ ℓ n E B f hf
  constructor
  · have h (i : Fin n) := descend_polynomial E.period_pos.ne' E.primitive _
      (rotate_twist E B hf i)
    choose g hg using h
    refine ⟨g, hg, ?_⟩
    intro g' hg'
    funext i
    exact map_injective _ (expand_injective E.period_pos.ne') ((hg' i).trans (hg i).symm)
  · intro g hg x i
    change (PowerSeries.expand ℓ E.period_pos.ne').toRingHom (eval x (g i)) = _
    rw [map_eval, hg i, eval_eval₂]
    refine eval₂Hom_congr ?_ ?_ rfl
    · ext c
      simp
    · funext j
      exact eval_twistForm E B x j

end Langlands.RootValuation
