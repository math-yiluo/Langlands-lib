import Langlands.Endoscopy.Tempered.ArthurSummedStatement

/-! # Proof of the restricted summed comparison of Arthur §6.4 -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
namespace ArthurSummed

open ComponentTerms

/-- Lemma 5.2.1 writes the spectral side as `c` times the elliptic signed sum.
Applying `SpectralSide.vanishing` gives the vanishing of (5.2.8) in Lemma 5.4.3. -/
theorem EllipticPair.signedSum_eq_zero (P : EllipticPair) (f : P.C.H) :
    P.C.signedSum P.C.ell f = 0 :=
  (P.L.vanishing P.lhs_eq (by exact_mod_cast P.c_pos.ne') P.embeds P.generic
    P.factorizes P.expands P.trivialOnlyAtOne P.regular P.vanishing).2 f

/-- For a generic parameter, the right side (5.2.13) of Lemma 5.2.2 is `1/8` times the
signed sum over `𝒮_ψ,ell = {x₁}`. -/
theorem DoubledPair.lhs_eq_signedSum (P : DoubledPair) (F : P.L.Fam) :
    P.L.lhs F = (1 / 8 : ℂ) * P.C.signedSum P.C.ell (P.L.member F) := by
  rw [P.lhs_eq, signedSum_of_generic P.generic, P.ell_eq, Finset.sum_singleton,
    P.generic.1, one_mul]

/-- As in Lemma 5.4.4, `SpectralSide.vanishing` with `c = 1/8` gives both
piecewise vanishing, including (5.2.12), and vanishing of the sum over `{x₁}`. -/
theorem DoubledPair.vanishing_all (P : DoubledPair) :
    (∀ i F, P.L.piece i F = 0) ∧ ∀ f, P.C.signedSum P.C.ell f = 0 :=
  P.L.vanishing P.lhs_eq_signedSum (by norm_num) P.embeds P.generic
    P.factorizes P.expands P.trivialOnlyAtOne P.regular P.vanishing

/-- The vanishing of (5.2.13) in Lemma 5.4.4. -/
theorem DoubledPair.signedSum_eq_zero (P : DoubledPair) (f : P.C.H) :
    P.C.signedSum P.C.ell f = 0 :=
  P.vanishing_all.2 f

/-- The component group of the companion `(G^∨, ψ)` is trivial, so its distinguished
element and its sign character are trivial. -/
theorem DoubledPair.companion_generic (P : DoubledPair) : P.Cv.Generic := by
  have hall : ∀ y : P.Cv.S, y = P.x₁v := fun y => by
    have hy : y ∈ (Finset.univ : Finset P.Cv.S) := Finset.mem_univ y
    rw [P.univ_eq] at hy
    exact Finset.mem_singleton.mp hy
  refine ⟨(hall _).trans (hall 1).symm, MonoidHom.ext fun y => ?_⟩
  rw [hall y, ← hall 1, map_one, MonoidHom.one_apply]

/-- The vanishing of (5.2.12) in Lemma 5.4.4, with `f'_{G^∨}(ψ, x₁) = (f^∨)^M(ψ₁)`, is
the full-sum identity for the companion `(G^∨, ψ)`. -/
theorem DoubledPair.companion_signedSum_eq_zero (P : DoubledPair) (g : P.Cv.H) :
    P.Cv.signedSum Finset.univ g = 0 := by
  obtain ⟨F, rfl⟩ := P.memberV_surjective g
  have h := P.vanishing_all.1 P.companion F
  rw [P.companion_eq] at h
  rw [signedSum_of_generic P.companion_generic, P.univ_eq, Finset.sum_singleton,
    P.endo_eq_levi]
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- To deduce (4.5.16) from (4.5.13), reverse the subtraction using
`sum_op_sub_endo` and cancel the nonzero constants `C_ψ` and `i_ψ`. -/
theorem ExceptionalPair.signedSum_eq_zero (P : ExceptionalPair) (f : P.C.H) :
    P.C.signedSum Finset.univ f = 0 := by
  have h := P.zeroS_sub_trR f
  rw [P.trR_eq_zero, P.zeroS_eq_zero, sub_zero] at h
  simp_rw [mul_assoc (P.iPsi : ℂ)] at h
  rw [← Finset.mul_sum, sum_op_sub_endo] at h
  have hC : (P.Cpsi : ℂ) ≠ 0 := by exact_mod_cast P.Cpsi_pos.ne'
  have hi : (P.iPsi : ℂ) ≠ 0 := by exact_mod_cast P.iPsi_ne_zero
  simpa [hC, hi] using h.symm

end ArthurSummed

open ArthurSummed ComponentTerms in
/-- Proof of `ArthurSummedStatement`. -/
theorem arthurSummed.{uS, uH, uS', uH', uM, uJ, uV, uW, uB, uR, uQ,
    uX, uF, uT, uI, uP, uK, uA, uZ} :
    ArthurSummedStatement.{uS, uH, uS', uH', uM, uJ, uV, uW, uB, uR, uQ,
      uX, uF, uT, uI, uP, uK, uA, uZ} :=
  ⟨fun P => summedOn_of_vanishing P.signedSum_eq_zero,
    fun P => ⟨summedOn_of_vanishing P.signedSum_eq_zero,
      summedOn_of_vanishing P.companion_signedSum_eq_zero⟩,
    fun P => summedOn_of_vanishing P.signedSum_eq_zero⟩

end Langlands.Endoscopy.Tempered
