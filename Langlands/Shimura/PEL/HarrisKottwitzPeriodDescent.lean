import Langlands.Shimura.PEL.HarrisKottwitzPeriodIntegers
import Langlands.Shimura.Unitary.KottwitzSplitChartExtensionLevel
import Langlands.Shimura.Unitary.KottwitzFrobeniusOrbits
import Langlands.Shimura.Unitary.KottwitzSplitChartDescent

/-! # Integral descent along the period extension -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open KottwitzLocal KottwitzUnramified KottwitzDual IsLocalRing
open scoped TensorProduct
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {p r : ℕ} [Fact p.Prime] (U : FrobeniusExtension.{0} p r)
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "σ" => U.frobenius
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

theorem periodFrob_mem (a : J) : σ a ∈ O ↔ a ∈ O := by
  change U.embedding (σ a) ∈ geometricIntegers p ↔ _
  rw [U.arithmetic, algEquiv_mem_geometricIntegers_iff]
  rfl

/-- The arithmetic Frobenius restricted to the period integers. -/
def integerFrob : O →+* O :=
  (σ).toRingEquiv.toRingHom.restrict (O) (O) (by intro a ha; exact (periodFrob_mem U a).mpr ha)

local notation "D" => U.localData
private theorem periodFrob_congr (m : ℕ) (a : (D).Integers) (b : (D).Integers)
    (hb : b.val = (σ ^ m) a.val) : (D).residue b = (D).residue a ^ (p ^ m) := by
  have ha := (mem_geometricIntegers_iff_norm_le_one _).mp
    ((U.mem_integers_iff _).mp a.property)
  have he (j : ℕ) : U.embedding ((σ ^ j) a.val) =
      ((geometricFrobenius p)⁻¹ ^ j) (U.embedding a.val) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        U.arithmetic, ih]; rfl
  have hlt : ‖U.embedding ((b - a ^ (p ^ m) : (D).Integers) : J)‖ < 1 := by
    change ‖U.embedding (b.val - a.val ^ (p ^ m))‖ < 1
    rw [hb, map_sub, map_pow, he]
    exact norm_geometricFrobenius_inv_pow_sub_lt m _ ha
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal]
  intro hu
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  have hz' := (mem_geometricIntegers_iff_norm_le_one _).mp
    ((U.mem_integers_iff _).mp z.property)
  have h := mul_lt_of_lt_one_left (norm_pos_iff.mpr (show U.embedding z.val ≠ 0 from
    (map_ne_zero_iff _ U.embedding.injective).mpr (by
      intro h
      have : z = 0 := Subtype.ext h
      simp [this] at hz))) hlt
  rw [← norm_mul, ← map_mul, ← Subring.coe_mul, hz, Subring.coe_one, map_one, norm_one] at h
  exact (not_lt_of_ge hz') h

theorem integerFrob_separates (m : ℕ) (hm : 0 < m) (hr : m < r) :
    ∃ a : O, IsUnit (a - (integerFrob U)^[m] a) := by
  have hd := (D).ramificationIndex_mul_residueDegree
  rw [U.unramified, one_mul, U.cyclic.2.1] at hd
  have hc : Nat.card (D).ResidueField = p ^ r := (D).residueCardinality_eq_pow.trans (by rw [hd])
  let := (D).finite_residueField
  let := Fintype.ofFinite (D).ResidueField
  have hp := (Fact.out : p.Prime).one_lt
  have hn : ¬ ∀ u : (D).ResidueFieldˣ, u ^ (p ^ m - 1) = 1 := by
    intro h
    have hdvd := (FiniteField.forall_pow_eq_one_iff _ _).mp h
    rw [← Nat.card_eq_fintype_card, hc] at hdvd
    have h₁ := Nat.pow_lt_pow_right hp hr
    have h₂ := Nat.one_lt_pow hm.ne' hp
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨u, hu⟩ := not_forall.mp hn
  obtain ⟨a, ha⟩ := residue_surjective (u : (D).ResidueField)
  let x : O := ⟨a.val, (U.mem_integers_iff _).mp a.property⟩
  let y := (integerFrob U)^[m] x
  let b : (D).Integers := ⟨y.val, (U.mem_integers_iff _).mpr y.property⟩
  have hb (j : ℕ) : ((integerFrob U)^[j] x).val = (σ ^ j) a.val := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ', AlgEquiv.mul_apply, ← ih]
      rfl
  have h : IsUnit (a - b) := by
    rw [← residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero, periodFrob_congr U m a b (hb m), ha]
    intro he
    apply hu
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply mul_right_cancel₀ u.ne_zero
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), one_mul, ← he]
  obtain ⟨z, hz⟩ := h.exists_right_inv
  refine ⟨x, IsUnit.of_mul_eq_one (⟨z.val, (U.mem_integers_iff _).mp z.property⟩ : O) ?_⟩
  exact Subtype.ext (congrArg (fun t : (D).Integers => t.val) hz)

section Trace
variable {X : Type} [AddCommGroup X] [Module (virtualIntegers U) X]
  (M N : Submodule (virtualIntegers U) X) (F : X →+ X)
  (hF : ∀ (a : (virtualIntegers U)) (x : X), F (a • x) = integerFrob U a • F x)

include hF in
private theorem eliminate (m : ℕ) (hm : m < r) (c : ℕ → O) (hc : IsUnit (c 0))
    (h : ∀ x ∈ M, ∑ i ∈ Finset.range (m+1), c i • F^[i] x ∈ N) : M ≤ N := by
  induction m generalizing c with
  | zero =>
    intro x hx
    obtain ⟨z, hz⟩ := hc.exists_left_inv
    simpa [smul_smul, hz] using N.smul_mem z (h x hx)
  | succ m ih =>
    obtain ⟨a, ha⟩ := integerFrob_separates U _ (Nat.succ_pos _) hm
    let b := (integerFrob U)^[m+1] a
    apply ih (by omega) (fun i => c i * ((integerFrob U)^[i] a - b)) (hc.mul ha)
    intro x hx
    have hs (i : ℕ) : F^[i] (a • x) = (integerFrob U)^[i] a • F^[i] x := by
      induction i with
      | zero => rfl
      | succ i hi => simp only [Function.iterate_succ_apply', hi, hF]
    have ht := N.sub_mem (h _ (M.smul_mem a hx)) (N.smul_mem b (h x hx))
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at ht
    have he (i : ℕ) : c i • F^[i] (a • x) - b • c i • F^[i] x =
        (c i * ((integerFrob U)^[i] a - b)) • F^[i] x := by
      rw [hs, smul_comm b, ← smul_sub, ← sub_smul, smul_smul]
    simp only [he] at ht
    rw [Finset.sum_range_succ] at ht
    simpa only [b, sub_self, mul_zero, zero_smul, add_zero] using ht

include hF in
theorem le_of_period_fixed (hM : ∀ x ∈ M, F x ∈ M) (hr : ∀ x, F^[r] x = x)
    (hfix : ∀ x ∈ M, F x = x → x ∈ N) : M ≤ N := by
  have hp := U.cyclic.pos
  apply eliminate U M N F hF (r-1) (by omega) (fun _ => 1) isUnit_one
  intro x hx
  simp only [Nat.sub_add_cancel hp, one_smul]
  apply hfix
  · apply Submodule.sum_mem
    intro i hi
    clear hi
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply']; exact hM _ ih
  · rw [map_sum]
    simp_rw [← Function.iterate_succ_apply']
    suffices (∑ i ∈ Finset.range r, F^[i+1] x) + F^[0] x =
        (∑ i ∈ Finset.range r, F^[i] x) + x from add_right_cancel this
    rw [← Finset.sum_range_succ' (fun i => F^[i] x), Finset.sum_range_succ, hr]
end Trace

open AlgebraInvolution
variable {A : Type} [Ring A] [Algebra ℚ A]
local notation "V" => (J ⊗[ℚ] A)
local notation "ι" => IsScalarTower.toAlgHom ℚ ℚ_[p] J
local notation "τ" => (σ).toAlgHom.restrictScalars ℚ
local notation "Φ" => changeCoefficients (A := A) τ

theorem periodFrob_iterate (x : V) (m : ℕ) :
    (Φ)^[m] x = changeCoefficients ((σ ^ m).toAlgHom.restrictScalars ℚ) x := by
  induction m with
  | zero =>
    change x = changeCoefficients (AlgHom.id ℚ J) x
    rw [changeCoefficients_id]; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', ← AlgHom.comp_apply,
      ← changeCoefficients_comp]
    rfl

theorem periodOrder_le (M N : Submodule O V) (hM : ∀ x ∈ M, Φ x ∈ M)
    (h : ∀ x : ℚ_[p] ⊗[ℚ] A, changeCoefficients ι x ∈ M → changeCoefficients ι x ∈ N) :
    M ≤ N := by
  apply le_of_period_fixed U M N (Φ).toLinearMap.toAddMonoidHom _ hM
  · intro x
    change (Φ)^[r] x = x
    rw [periodFrob_iterate, U.cyclic.pow_eq_one]
    change changeCoefficients (AlgHom.id ℚ J) x = x
    rw [changeCoefficients_id]; rfl
  · intro x hx hfix
    change Φ x = x at hfix
    rw [changeCoefficients_eq_rTensor] at hfix
    obtain ⟨y, hy⟩ := rTensor_mem_range_of_fixed (ι).toLinearMap (τ).toLinearMap
      (fun a ha => U.cyclic.2.2.2.2 a ha) x hfix
    have he : changeCoefficients ι y = x := by rwa [changeCoefficients_eq_rTensor]
    rw [← he] at hx ⊢
    exact h y hx
  · intro a x
    change Φ (a.val • x) = σ a.val • Φ x
    rw [Algebra.smul_def, _root_.map_mul, changeCoefficients_scalar, Algebra.smul_def]
    rfl

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
