import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryMoments

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.RankTwoMoments

open Langlands.BaseChange Langlands.Correspondence Langlands.Unramified
open scoped ComplexConjugate

private theorem pair_of_coefficients (s d : ℂ) (hd : d ≠ 0) :
    ∃ z : Pair, trace z = s ∧ det z = d := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ 2 - 4 * d) (n := 2) (by decide)
  let x := (s + b) / 2
  let y := (s - b) / 2
  have h : x * y = d := by dsimp [x, y]; linear_combination -hb / 4
  have hn := mul_ne_zero_iff.mp (h.symm ▸ hd : x * y ≠ 0)
  refine ⟨![Units.mk0 x hn.1, Units.mk0 y hn.2], ?_, h⟩
  change x + y = s
  dsimp [x, y]
  ring

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

theorem eval_ordinaryTest (z : Pair) (m : ℕ) (k : ℤ) :
    eval F z (ordinaryTest F m k) = trace z ^ m * det z ^ k := by
  let u := (standardHeckeElement_last_isUnit F 1).unit
  let φ := Units.map (eval F z).toMonoidHom
  rw [ordinaryTest, map_mul, map_pow, eval_U]
  change _ * ((φ (u ^ k) : ℂˣ) : ℂ) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  change _ * (eval F z (D F)) ^ k = _
  rw [eval_D]

private theorem character_pair (χ : SphericalHeckeAlgebra F 1 →ₐ[ℂ] ℂ)
    (hadj : ∀ i : Fin 3, conj (χ (standardHeckeElement F 1 i)) =
      conj (χ (D F)) * χ (standardHeckeElement F 1 i.rev)) :
    ∃ z : Pair, Hermitian z ∧ χ = eval F z := by
  have h₀ := hadj 0
  change conj (χ (standardHeckeElement F 1 0)) = conj (χ (D F)) * χ (D F) at h₀
  rw [standardHeckeElement_zero, map_one, map_one] at h₀
  have hd : ‖χ (D F)‖ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at h₀
    norm_cast at h₀
    nlinarith [norm_nonneg (χ (D F))]
  obtain ⟨z, hs, hp⟩ := pair_of_coefficients (χ (U F)) (χ (D F))
    (norm_ne_zero_iff.mp (hd.symm ▸ one_ne_zero))
  refine ⟨z, ⟨hp.symm ▸ hd, ?_⟩, ?_⟩
  · have h₁ := hadj 1
    change conj (χ (standardHeckeElement F 1 1)) =
      conj (χ (D F)) * χ (standardHeckeElement F 1 1) at h₁
    rw [hs, hp, U, map_smul, smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal, h₁,
      mul_left_comm, ← mul_assoc (χ (D F)), mul_comm (χ (D F)), ← h₀, one_mul]
  · have he := kpSatakeEvaluation_spec F (Eigenvalues.ofTuple z)
    apply IsSatakeCharacter.unique _ he
    intro i
    rw [← he i]
    change χ _ = eval F z _
    fin_cases i
    · change χ (standardHeckeElement F 1 0) = eval F z (standardHeckeElement F 1 0)
      rw [standardHeckeElement_zero, map_one, map_one]
    · have hq : (0 : ℝ) < F.canonicalTopologicalData.residueCardinality := by
        exact_mod_cast Nat.zero_lt_of_lt F.canonicalTopologicalData.residueCardinality_gt_one
      have heq := (eval_U F z).trans hs
      rw [U, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at heq
      exact mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hq).ne')) heq.symm
    · exact (hp.symm.trans (eval_D F z).symm)

/-- A common standard eigenvector in a smooth unitary representation gives a
Hermitian tuple realizing the whole corner character. -/
theorem character_pair_of_form {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ (GeneralLinear 2 F.Carrier) E) (hρ : IsSmooth ρ)
    (b : InvariantPositiveForm ρ) (x : fixedVectors ρ (sphericalSubgroup F 1))
    (hx : x ≠ 0) (χ : SphericalHeckeAlgebra F 1 →ₐ[ℂ] ℂ)
    (hχ : ∀ f, PairedHecke.corner F ρ hρ f x = χ f • x) :
    ∃ z : Pair, Hermitian z ∧ χ = eval F z := by
  apply character_pair F χ
  exact PairedHecke.scalar_conj_adjoint F ρ hρ b x (fun i => χ (standardHeckeElement F 1 i))
    (fun i => hχ _) (fun h => hx (Subtype.ext h))

end Langlands.KazhdanPatterson.RankTwoMoments
