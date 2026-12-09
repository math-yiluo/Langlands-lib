import Langlands.Covering.KazhdanPatterson.KPSphericalIntertwinerProof
import Langlands.Covering.KazhdanPatterson.KPRootPowerWeyl
import Langlands.Covering.KazhdanPatterson.KPFiniteSphericalFactor
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement
import Mathlib.Algebra.Ring.GeomSum

/-! # The finite-place spherical factor at an exceptional character -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open NumberField IsDedekindDomain KTheory ValuativeRel
open GlobalClassFieldTheory.Reciprocity
open Langlands.Covering.GenuineAutomorphic Langlands.GroupTheory
open GeneralLinear (BlockShape permutationInversions mem_permutationInversions_iff)
open GeneralLinear.Iwasawa (diagonalUnits)
open scoped NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem longestFactorProduct {x : ℂ} (hx : ‖x‖ < 1) (r : ℕ) :
    (∏ ij ∈ permutationInversions r Fin.revPerm,
      (1 - x ^ (ij.2.val - ij.1.val + 1)) / (1 - x ^ (ij.2.val - ij.1.val))) =
    ∏ k ∈ Finset.range r, ∑ j ∈ Finset.range (k + 1), x ^ j := by
  have hne (k : ℕ) : 1 - x ^ (k + 1) ≠ 0 := by
    intro he
    have h := pow_lt_one₀ (norm_nonneg x) hx (Nat.succ_ne_zero k)
    rw [← norm_pow, ← sub_eq_zero.mp he, norm_one] at h
    exact (lt_irrefl 1) h
  have hxne : 1 - x ≠ 0 := by simpa using hne 0
  have htelescope (j : ℕ) :
      (∏ k ∈ Finset.range j, (1 - x ^ (k + 2)) / (1 - x ^ (k + 1))) =
        (1 - x ^ (j + 1)) / (1 - x) := by
    induction j with
    | zero => simp [hxne]
    | succ j ih =>
      rw [Finset.prod_range_succ, ih]
      field_simp [hxne, hne j]
  have hinv (ij : Fin r × Fin r) :
      ij ∈ permutationInversions r Fin.revPerm ↔
        ij.2 ∈ Finset.univ ∧ ij.1 ∈ Finset.univ.filter (· < ij.2) := by
    rw [mem_permutationInversions_iff]
    simp only [Finset.mem_univ, Finset.mem_filter, true_and, Fin.revPerm_apply]
    constructor
    · exact And.left
    · intro h
      refine ⟨h, ?_⟩
      change ij.1.rev.val > ij.2.rev.val
      rw [Fin.val_rev, Fin.val_rev]
      have hlt : ij.1.val < ij.2.val := h
      have hj := ij.2.isLt
      omega
  rw [Finset.prod_finset_product_right _ Finset.univ
    (fun j => Finset.univ.filter (· < j)) hinv, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro j _
  have hreindex :
      (∏ i ∈ Finset.univ.filter (· < j),
        (1 - x ^ (j.val - i.val + 1)) / (1 - x ^ (j.val - i.val))) =
      ∏ k ∈ Finset.range j.val, (1 - x ^ (k + 2)) / (1 - x ^ (k + 1)) := by
    refine Finset.prod_bij (fun i _ => j.val - i.val - 1) ?_ ?_ ?_ ?_
    · intro i hi
      have hlt : i.val < j.val := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    · intro i hi i' hi' he
      have hlt : i.val < j.val := (Finset.mem_filter.mp hi).2
      have hlt' : i'.val < j.val := (Finset.mem_filter.mp hi').2
      exact Fin.ext (by omega)
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      have hj := j.isLt
      let i : Fin r := ⟨j.val - k - 1, by omega⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change j.val - k - 1 < j.val
        omega
      · change j.val - (j.val - k - 1) - 1 = k
        omega
    · intro i hi
      have hlt : i.val < j.val := (Finset.mem_filter.mp hi).2
      have he : j.val - i.val - 1 + 1 = j.val - i.val := by omega
      rw [show j.val - i.val - 1 + 2 = j.val - i.val + 1 by omega, he]
  rw [hreindex, htelescope, div_eq_iff hxne]
  exact (geom_sum_mul_neg x (j.val + 1)).symm

/-- The factors for the positive roots of an exceptional character telescope to a
product of geometric sums in the inverse residue cardinality. -/
theorem kpLocalExceptionalSphericalFactor
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n r : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (ω : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ)
    (hω : IsKPExceptionalCharacter σ H c hA hσ ω)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1) :
    (∏ ij ∈ permutationInversions r Fin.revPerm,
      kpSphericalRankOneFactor 1 π (kpRootPowerCharacter σ H c n hA hσ ω ij.1 ij.2)) =
    ∏ k ∈ Finset.range r, ∑ j ∈ Finset.range (k + 1), ((LocalField.residueCardinality F : ℂ)⁻¹) ^ j := by
  let x : ℂ := (LocalField.residueCardinality F : ℂ)⁻¹
  have hx : ‖x‖ < 1 := by
    change ‖(LocalField.residueCardinality F : ℂ)⁻¹‖ < 1
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  change _ = ∏ k ∈ Finset.range r, ∑ j ∈ Finset.range (k + 1), x ^ j
  rw [← longestFactorProduct hx r]
  apply Finset.prod_congr rfl
  intro ⟨i, j⟩ hij
  have hlt : i < j := ((mem_permutationInversions_iff r Fin.revPerm (i, j)).mp hij).1
  have hle : i.val ≤ j.val := hlt.le
  have hχ : (kpRootPowerCharacter σ H c n hA hσ ω i j π : ℂ) = x ^ (j.val - i.val) := by
    rw [kpRootPowerCharacter_exceptional σ H c hA hσ ω hω,
      MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, kpAbsoluteValueCharacter_apply,
      LocalField.residueNormalizedAbsoluteValue_of_ord_one F hπ,
      Complex.ofReal_inv, Complex.ofReal_natCast, ← Int.ofNat_sub hle, zpow_natCast]
  simp only [kpSphericalRankOneFactor, Complex.ofReal_one, one_mul, hχ,
    GeneralLinear.PositiveSpherical.residueUnit_val, NNReal.coe_natCast,
    Complex.ofReal_natCast, ← show x = (LocalField.residueCardinality F : ℂ)⁻¹ from rfl, pow_succ']

/-- The geometric product in the residue cardinality gives the Whittaker
correction for a singleton finite place. -/
theorem kpFinitePlaceWhittakerCorrection {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (r : ℕ) :
    (∏ k ∈ Finset.range r, ∑ j ∈ Finset.range (k + 1),
      ((LocalField.residueCardinality (HeightOneSpectrum.adicAbv K p).Completion : ℂ)⁻¹) ^ j) =
    kpWhittakerCorrection r {Sum.inl p} := by
  have hq : LocalField.residueCardinality (HeightOneSpectrum.adicAbv K p).Completion =
      Ideal.absNorm p.asIdeal := by
    rw [LocalField.residueCardinality, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact finitePlaceCompletion_residueField_card p
  rw [hq, kpWhittakerCorrection, Finset.prod_singleton, Sum.elim_inl]

end Langlands.KazhdanPatterson
