import Langlands.Endoscopy.TwistedTransferFactor.ChiOrbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Calculation of the signed orbit multiplier -/

namespace Langlands.Endoscopy.TwistedTransferFactor

open TransferFactor hiding rootArgument
open SimultaneousTransfer (rootArgument)

universe u v w

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
  {X : Type w} [AddCommGroup X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
  {R : Finset X} {a : X → Kˣ} {χ χ' : X → Kˣ → ℂˣ} {α : X} {z : Kˣ}

private theorem oppArgument (b : Bool) (s : ℂˣ) (z a a' : Kˣ) (h : (a' : K) = -a.val) :
    rootArgument b s z a = (z : K) ^ normExponent b s * rootArgument b s⁻¹ z⁻¹ a' := by
  have hs : s⁻¹ = -1 ↔ s = -1 := by rw [inv_eq_iff_eq_inv, inv_neg, inv_one]
  simp only [rootArgument, normExponent, inv_eq_one, hs, Units.val_inv_eq_inv_val, h]
  split_ifs <;> field_simp <;> ring

/-- Transport the argument when the flag and the two dual norm tests agree. -/
theorem mapRootArgument (b : Bool) (s s' : ℂˣ) (z z' a a' : Kˣ) (σ : K ≃ₐ[F] K)
    (h1 : s = 1 ↔ s' = 1) (hn : s = -1 ↔ s' = -1)
    (hz : σ (z : K) = z') (ha : σ (a : K) = a') :
    σ (rootArgument b s z a) = rootArgument b s' z' a' := by
  simp only [rootArgument, h1, hn]
  split_ifs <;> simp only [map_one, map_add, map_sub, map_div₀, map_pow, hz, ha]

/-- The a-datum supplies a lift even when `1 + z` vanishes. -/
theorem existsOrbitLift (ha : IsADatum ρ R a) (hα : α ∈ R)
    (hz : z ∈ rootFieldUnits ρ α)
    (hneg : ∀ σ : K ≃ₐ[F] K, ρ σ α = -α → σ (z : K) = (z : K)⁻¹) :
    ∃ t, IsOrbitLift ρ α z t := by
  by_cases hs : IsSymmetric ρ α
  · by_cases hu : (z : K) + 1 = 0
    · refine ⟨a α, fun σ hσ => ?_, fun σ hσ => ?_, fun h => (h hs).elim⟩
      · rw [← ha.galois σ α hα, hσ]
      · rw [← ha.galois σ α hα, hσ, ha.neg α hα, eq_neg_of_add_eq_zero_left hu]
        simp
    · refine ⟨Units.mk0 _ hu, fun σ hσ => ?_, fun σ hσ => ?_, fun h => (h hs).elim⟩
      · rw [Units.val_mk0, map_add, map_one, hz σ hσ]
      · rw [Units.val_mk0, map_add, map_one, hneg σ hσ, mul_add, mul_inv_cancel₀ z.ne_zero,
          mul_one, add_comm]
  · exact ⟨z, hz, fun σ hσ => (hs ⟨σ, hσ⟩).elim, fun _ => rfl⟩

private theorem chiPow (hχ : IsChiDatum ρ R χ) (hα : α ∈ R)
    {t : Kˣ} (ht : t ∈ rootFieldUnits ρ α) (e : ℕ) : χ α (t ^ e) = χ α t ^ e := by
  induction e with
  | zero =>
    rw [pow_zero, pow_zero]
    have h := hχ.map_mul α hα 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [one_mul] at h
    exact mul_eq_left.mp h.symm
  | succ n ih =>
    rw [pow_succ, hχ.map_mul α hα _ (Subgroup.pow_mem _ ht n) _ ht, ih, pow_succ]

private theorem signedChange (hχ : IsChiDatum ρ R χ) (hχ' : IsChiDatum ρ R χ')
    (hα : α ∈ R) {p m : Kˣ} {e : ℕ} (hp : p ∈ rootFieldUnits ρ α)
    (hm : m ∈ rootFieldUnits ρ α) (he : p = z ^ e * m)
    (hop : ∀ σ : K ≃ₐ[F] K, ρ σ α = -α → σ (p : K) = m) (t : Kˣ) (ht : IsOrbitLift ρ α z t) :
    signedOrbitValue ρ χ' α p m / signedOrbitValue ρ χ α p m = (χ' α t / χ α t) ^ e := by
  have ht' := (rootFieldUnits ρ α).pow_mem ht.1 e
  rw [div_pow, ← chiPow hχ' hα ht.1, ← chiPow hχ hα ht.1]
  by_cases hs : IsSymmetric ρ α
  · let u := p / t ^ e
    have hu := (rootFieldUnits ρ α).div_mem hp ht'
    have hu' : u ∈ pmRootFieldUnits ρ α := by
      rintro σ (hσ | hσ)
      · exact hu σ hσ
      · simp only [u, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, map_div₀, map_pow]
        rw [hop σ hσ]
        conv_rhs => rw [he, Units.val_mul, Units.val_pow_eq_pow_val, ht.2.1 σ hσ, mul_pow]
        rw [mul_div_mul_left _ _ (pow_ne_zero e z.ne_zero)]
    have huχ : χ' α u = χ α u :=
      (hχ'.quadratic α hα hs u hu').trans (hχ.quadratic α hα hs u hu').symm
    have huEq : u * t ^ e = p := div_mul_cancel _ _
    simp only [signedOrbitValue, ite_eq_left hs]
    rw [← huEq, hχ'.map_mul α hα u hu _ ht', hχ.map_mul α hα u hu _ ht', huχ,
        mul_div_mul_left_eq_div]
  · have calcOrbit {ψ : X → Kˣ → ℂˣ} (hψ : IsChiDatum ρ R ψ) :
        signedOrbitValue ρ ψ α p m = ψ α (t ^ e) := by
      rw [signedOrbitValue, ite_eq_right hs, hψ.neg α hα m hm, he, ← ht.2.2 hs,
        hψ.map_mul α hα _ ht' m hm, mul_inv_cancel_right]
    rw [calcOrbit hχ', calcOrbit hχ]

/-- All four cases of the KS root argument, for any two systems of χ-data. -/
theorem chiOrbit : ChiOrbitStatement.{u,v,w} := by
  intro F K _ _ _ X _ ρ R a χ χ' ha hχ hχ' α hα z hz hneg b s hp
  let p := Units.mk0 _ hp
  have he := oppArgument b s z (a α) (a (-α)) (ha.neg α hα)
  have hm : SimultaneousTransfer.rootArgument b s⁻¹ z⁻¹ (a (-α)) ≠ 0 := by
    intro h
    apply hp
    rw [he, h, mul_zero]
  let m := Units.mk0 _ hm
  have he' : p = z ^ normExponent b s * m := by
    apply Units.ext
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact he
  have hu : p ∈ rootFieldUnits ρ α := by
    intro σ hσ
    exact mapRootArgument b s s z z (a α) (a α) σ Iff.rfl Iff.rfl (hz σ hσ)
      (by rw [← ha.galois σ α hα, hσ])
  have hv : m ∈ rootFieldUnits ρ α := by
    rw [he'] at hu
    exact (Subgroup.mul_mem_cancel_left _ (Subgroup.pow_mem _ hz _)).mp hu
  refine ⟨existsOrbitLift ha hα hz hneg, hu, hm, hv, he', signedChange hχ hχ' hα hu hv he' ?_⟩
  intro σ hσ
  exact mapRootArgument b s s⁻¹ z z⁻¹ (a α) (a (-α)) σ (by rw [inv_eq_one])
    (by rw [inv_eq_iff_eq_inv, inv_neg, inv_one])
    (by rw [Units.val_inv_eq_inv_val, hneg σ hσ]) (by rw [← ha.galois σ α hα, hσ])

end Langlands.Endoscopy.TwistedTransferFactor
