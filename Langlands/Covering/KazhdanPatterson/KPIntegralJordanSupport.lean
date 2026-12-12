import Langlands.Covering.KazhdanPatterson.KPIntegralJordanDecomposition
import Langlands.Covering.KazhdanPatterson.KPIntegralTorsionConjugacy
import Langlands.LinearAlgebra.MatrixSquarefreeAnnihilatorConjugacy
import Mathlib.FieldTheory.Separable

/-! # Integral conjugates and the centralizer of the finite-order part -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix Polynomial IsLocalRing Filter ValuativeRel CharZeroLocalField
open scoped _root_.Topology

private theorem exists_integral_intertwiner_of_field_conjugate {F : Type*} [Field F]
    (O : Subring F) [IsLocalRing O] {r m : ℕ}
    (s t : GeneralLinear (r + 1) O) (hs : s ^ m = 1) (ht : t ^ m = 1)
    (hm : IsUnit (m : O)) (x : GeneralLinear (r + 1) F)
    (hx : GeneralLinearGroup.map O.subtype t = x⁻¹ * GeneralLinearGroup.map O.subtype s * x) :
    ∃ y : GeneralLinear (r + 1) O, t * y = y * s := by
  let φ := GeneralLinearGroup.map (n := Fin (r + 1)) O.subtype
  let ρ := GeneralLinearGroup.map (n := Fin (r + 1)) (residue O)
  have hchar : s.val.charpoly = t.val.charpoly := by
    apply Polynomial.map_injective O.subtype Subtype.val_injective
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
    change (φ s).val.charpoly = (φ t).val.charpoly
    rw [show φ t = x⁻¹ * φ s * x from hx]
    simpa only [Units.val_mul, Matrix.coe_units_inv] using
      (Matrix.charpoly_units_conj' x (φ s).val).symm
  have hchar' : (ρ s).val.charpoly = (ρ t).val.charpoly := by
    change (s.val.map (residue O)).charpoly = (t.val.map (residue O)).charpoly
    rw [Matrix.charpoly_map, Matrix.charpoly_map, hchar]
  have hn : (m : ResidueField O) ≠ 0 := by
    have h := hm.map (residue O)
    rwa [map_natCast, isUnit_iff_ne_zero] at h
  have hsq : Squarefree (X ^ m - C (1 : ResidueField O)) :=
    (Polynomial.separable_X_pow_sub_C 1 hn one_ne_zero).squarefree
  have hpow (a : GeneralLinear (r + 1) O) (ha : a ^ m = 1) :
      aeval (ρ a).val (X ^ m - C (1 : ResidueField O)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, map_one, ← Units.val_pow_eq_pow_val, ← map_pow,
      ha, map_one]
    exact sub_self _
  obtain ⟨z, hz⟩ := matrixConj_of_squarefree_annihilator_of_charpoly_eq (ρ s).val (ρ t).val
    hsq (hpow s hs) (hpow t ht) hchar'
  have hz' : z * ρ s * z⁻¹ = ρ t := Units.ext hz
  exact exists_integral_intertwiner_of_reduction_intertwiner O s t hs ht hm z
    (by change ρ t * z = z * ρ s; rw [← hz', inv_mul_cancel_right])

private theorem jordan_conj {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {p : ℕ} {g s u : G} (h : IsTopologicalJordanDecomposition p g s u) (x : G) :
    IsTopologicalJordanDecomposition p (MulAut.conj x g) (MulAut.conj x s) (MulAut.conj x u) := by
  obtain ⟨rfl, hsu, ⟨m, hm, hpm, hs⟩, hu⟩ := h
  have hcont : Continuous (MulAut.conj x : G → G) := by
    change Continuous (fun y : G => x * y * x⁻¹)
    exact (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨map_mul _ _ _, hsu.map (MulAut.conj x), ⟨m, hm, hpm, ?_⟩, ?_⟩
  · rw [← map_pow, hs, map_one]
  · simpa only [Function.comp_def, map_pow, map_one] using (hcont.tendsto 1).comp hu

/-- An integral conjugate of `g = s * u` is obtained by first conjugating the
topologically unipotent part within the centralizer of the finite-order part
and then by an integral matrix. -/
def KPIntegralJordanSupport (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r : ℕ) : Prop :=
  let K := GeneralLinearGroup.integralSubgroup (Fin (r + 1))
    (Valuation.integer (ValuativeRel.valuation F))
  ∀ g s u x : GeneralLinear (r + 1) F,
    g ∈ K → IsTopologicalJordanDecomposition (residueChar F) g s u →
      (x⁻¹ * g * x ∈ K ↔ ∃ z, Commute z s ∧ z⁻¹ * u * z ∈ K ∧ ∃ k ∈ K, x = z * k)

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ}

local notation "O" => Valuation.integer (ValuativeRel.valuation F)
local notation "G" => GeneralLinear (r + 1) F
local notation "K" => GeneralLinearGroup.integralSubgroup (Fin (r + 1)) O

/-- Integrality of both finite-order parts gives residue conjugacy and hence an
integral conjugator. The remaining factor of `x` centralizes `s`. -/
theorem kpIntegralJordanSupport : KPIntegralJordanSupport F r := by
  intro g s u x hg h
  have hp := residueChar_prime F
  have hK : IsClosed (K : Set G) :=
    (GeneralLinearGroup.isCompact_integralSubgroup (Fin (r + 1)) O
      (IsNonarchimedeanLocalField.isCompact_closedBall F 1)).isClosed
  have hs := ((h.mem_subgroup_iff hp.pos K hK).mp hg).1
  constructor
  · intro hx
    let t := x⁻¹ * s * x
    have ht' : t ∈ K ∧ x⁻¹ * u * x ∈ K := by
      simpa only [MulAut.conj_apply, inv_inv] using
        ((jordan_conj h x⁻¹).mem_subgroup_iff hp.pos K hK).mp
          (show MulAut.conj x⁻¹ g ∈ K by simpa only [MulAut.conj_apply, inv_inv] using hx)
    obtain ⟨m, -, hpm, hsm⟩ := h.2.2.1
    have htm : t ^ m = 1 := by
      have htc : (MulAut.conj x⁻¹ s) ^ m = 1 := by rw [← map_pow, hsm, map_one]
      simpa only [MulAut.conj_apply, inv_inv, t] using htc
    have hm : IsUnit (m : O) := by
      apply isUnit_of_map_unit (residue O)
      rw [map_natCast, isUnit_iff_ne_zero]
      let _ : CharP (ResidueField O) (residueChar F) := ringChar.charP _
      exact (CharP.cast_eq_zero_iff (ResidueField O) (residueChar F) m).not.mpr
        (hp.coprime_iff_not_dvd.mp hpm)
    let φ := GeneralLinearGroup.map (n := Fin (r + 1)) (Subring.subtype O)
    obtain ⟨a, ha⟩ : ∃ a, φ a = s :=
      (Conductor.mem_integralSubgroup O r s).2 ((GeneralLinearGroup.mem_integralSubgroup _ _ _).1 hs)
    obtain ⟨b, hb⟩ : ∃ b, φ b = t :=
      (Conductor.mem_integralSubgroup O r t).2 ((GeneralLinearGroup.mem_integralSubgroup _ _ _).1 ht'.1)
    have ham : a ^ m = 1 := Conductor.integral_map_injective O r (by
      change φ (a ^ m) = φ 1
      rw [map_pow, ha, hsm, map_one])
    have hbm : b ^ m = 1 := Conductor.integral_map_injective O r (by
      change φ (b ^ m) = φ 1
      rw [map_pow, hb, htm, map_one])
    obtain ⟨y, hy⟩ := exists_integral_intertwiner_of_field_conjugate O a b ham hbm hm x
      (by change φ b = x⁻¹ * φ a * x; rw [ha, hb])
    have hy' : t * φ y = φ y * s := by
      simpa only [map_mul, ha, hb] using congrArg φ hy
    have hyK : φ y ∈ K := (GeneralLinearGroup.mem_integralSubgroup _ _ _).2
      ((Conductor.mem_integralSubgroup O r (φ y)).1 ⟨y, rfl⟩)
    refine ⟨x * φ y, ?_, ?_, (φ y)⁻¹, (K).inv_mem hyK, (mul_inv_cancel_right _ _).symm⟩
    · change (x * φ y) * s = s * (x * φ y)
      calc
        _ = x * (t * φ y) := by rw [mul_assoc, ← hy']
        _ = _ := by dsimp only [t]; group
    · convert (K).mul_mem ((K).mul_mem ((K).inv_mem hyK) ht'.2) hyK using 1
      group
  · rintro ⟨z, hzs, hu, k, hk, rfl⟩
    have hzs' : z⁻¹ * s * z = s := by rw [mul_assoc, ← hzs.eq, inv_mul_cancel_left]
    have hzg : z⁻¹ * g * z = s * (z⁻¹ * u * z) := by
      calc
        _ = (z⁻¹ * s * z) * (z⁻¹ * u * z) := by rw [h.1]; group
        _ = _ := by rw [hzs']
    have hmem : z⁻¹ * g * z ∈ K := by
      rw [hzg]
      exact (K).mul_mem hs hu
    convert (K).mul_mem ((K).mul_mem ((K).inv_mem hk) hmem) hk using 1
    group

end Langlands.KazhdanPatterson
