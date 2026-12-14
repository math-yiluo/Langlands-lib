import Langlands.Covering.KazhdanPatterson.KPLeviScalarRelativeUnit
import Langlands.Covering.KazhdanPatterson.KPSplitTorsionLevi
import Langlands.Covering.KazhdanPatterson.KPRelativeUnitProduct
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerDiscriminant

/-! # Normalized unit comparison for a split torsion factor -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open BaseChange LocalField CharZeroLocalField JacquetLanglands

variable {F : Type} [Field F] {r n : ℕ}

/-- A root of a regular semisimple matrix is regular semisimple. -/
theorem kp_regular_of_power {g : GeneralLinear r F} (hreg : IsRegularSemisimple (g ^ n)) :
    IsRegularSemisimple g := by
  classical
  let E := (g ^ n).val.charpoly.SplittingField
  let φ : GeneralLinear r F →* GeneralLinear r E := Matrix.GeneralLinearGroup.map (algebraMap F E)
  let A := (φ (g ^ n)).val
  have hsep : A.charpoly.Separable := by
    change ((g ^ n).val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hreg.map
  have hsplit : A.charpoly.Splits := by
    change ((g ^ n).val.map (algebraMap F E)).charpoly.Splits
    rw [Matrix.charpoly_map]
    exact Polynomial.SplittingField.splits _
  obtain ⟨w, d, hd, hw⟩ := WeylTorus.exists_mul_eq_diagonal_mul _ hsep hsplit
  let b := w * φ g * w⁻¹
  have hbpow : (b ^ n).val = Matrix.diagonal d := by
    rw [show b ^ n = w * φ (g ^ n) * w⁻¹ by
      rw [map_pow φ]; exact conj_pow (a := w) (b := φ g) (i := n)]
    change w.val * A * w⁻¹.val = Matrix.diagonal d
    rw [hw, mul_assoc, Units.mul_inv, mul_one]
  have hdiag : b.val = Matrix.diagonal b.val.diag := by
    apply WeylTorus.eq_diagonal_of_commute_diagonal hd
    rw [← hbpow]
    exact congrArg Units.val ((Commute.refl b).pow_right n).eq
  have hb : IsRegularSemisimple b := by
    change b.val.charpoly.Separable
    rw [hdiag, Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
    rw [Units.val_pow_eq_pow_val, hdiag, Matrix.diagonal_pow] at hbpow
    have he := Matrix.diagonal_injective hbpow
    intro i j hij
    apply hd
    rw [← he]
    exact congrArg (· ^ n) hij
  have hφ : IsRegularSemisimple (φ g) :=
    (isRegularSemisimple_conj_iff w⁻¹ _).mp (by rw [inv_inv]; exact hb)
  change (g.val.map (algebraMap F E)).charpoly.Separable at hφ
  rwa [Matrix.charpoly_map, Polynomial.separable_map] at hφ

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "G" => GeneralLinear (r + 1) F
local notation "K" => standardMaximalCompact F (r + 1)
local notation "Δ" => kpWeylDiscriminantFactor

set_option maxHeartbeats 800000 in
/-- An integral split torsion translation preserves the normalized unit integral
on the common centralizer quotient of two regular semisimple elements. -/
theorem kpSplitTorsionRelativeUnit {s u : G} (hs : s ∈ K) (hc : Commute s u)
    (hsplit : s.val.charpoly.Splits) {m : ℕ} (hm : 0 < m) (hp : (residueChar F).Coprime m)
    (hsm : s ^ m = 1) (hg : IsRegularSemisimple (s * u)) (hu : IsRegularSemisimple u) :
    RelativeUnitComparison K (s * u) u 1 (Δ u) (Δ (s * u)) := by
  obtain ⟨B, z, d, k, hk, hz, hks, hku⟩ := kpSplitTorsionLevi (F := F) (r := r)
    s u hs hc hsplit m hm hp hsm
  let e : G ≃ₜ* G := {
    __ := (MulAut.conj k).symm
    continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
    continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  have he (x : G) : e x = k⁻¹ * x * k := rfl
  have hK (x : G) : x ∈ K ↔ e x ∈ K := by
    rw [he, (K).mul_mem_cancel_right hk, (K).mul_mem_cancel_left ((K).inv_mem hk)]
  have hr {x : G} (h : IsRegularSemisimple x) : IsRegularSemisimple (e x) :=
    (isRegularSemisimple_conj_iff k x).mpr h
  have hg' := hr hg
  have hu' := hr hu
  refine RelativeUnitComparison.of_equiv (χ := 1) e hK (fun _ => rfl) ?_
  rw [← kpWeylDiscriminantFactor_conj k u, ← kpWeylDiscriminantFactor_conj k (s * u),
    ← he, ← he]
  have hkg : e (s * u) = B.leviEmbedding F ((fun i => scalar (z i)) * d) := by
    rw [map_mul, he, he, hks, hku, map_mul]; rfl
  rw [hkg] at hg' ⊢
  rw [he, hku] at hu' ⊢
  exact kpLeviScalarRelativeUnit B z d hz hu' hg'

/-- The factor comparison in the split case of the centralizer of the powered torsion part. -/
def KPSplitFactorRelativeUnit (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r n : ℕ) : Prop :=
  ∀ (g s u : GeneralLinear r F) (x : Fˣ),
    IsTopologicalJordanDecomposition (residueChar F) g s u → s ∈ standardMaximalCompact F r →
    s.val.charpoly.Splits → s.val ^ n = algebraMap F _ x → n.Coprime (residueChar F) →
    residueNormalizedAbsoluteValue F (n : F) = 1 → IsRegularSemisimple (g ^ n) →
    RelativeUnitComparison (standardMaximalCompact F r) g u 1 (Δ (g ^ n)) (Δ g)

theorem kpSplitFactorRelativeUnit : KPSplitFactorRelativeUnit F r n := by
  cases r with
  | zero =>
    intro g s u x _ _ _ _ _ _ _
    rw [Subsingleton.elim g u, Subsingleton.elim (u ^ n) u]
    have h := RelativeUnitComparison.central (standardMaximalCompact F 0)
      (standardMaximalCompact F 0).one_mem (fun y => Commute.one_left y) u (Δ u)
    rwa [one_mul] at h
  | succ r =>
    intro g s u x h hs hsplit hsn hp hn hg
    obtain ⟨rfl, hc, ⟨m, hm, hpm, hsm⟩, hu⟩ := h
    have hr := kp_regular_of_power hg
    have he : (s * u) ^ n = scalar x * u ^ n := by
      rw [hc.mul_pow, show s ^ n = scalar x from Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hsn)]
    have hru : IsRegularSemisimple (u ^ n) := by
      rw [he] at hg
      simpa only [map_inv, inv_mul_cancel_left] using isRegularSemisimple_scalar_mul hg x⁻¹
    have hlim : HasCoprimePowersTendingToOne n u := ⟨_, (residueChar_prime F).pos, hp, hu⟩
    have hΔ : Δ ((s * u) ^ n) = Δ u := by
      rw [he, ← kpWeylDiscriminantFactor_pow_eq_of_tendsto_coprime u hn hlim hru,
        kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul]; rfl
    rw [hΔ]
    exact kpSplitTorsionRelativeUnit hs hc hsplit hm hpm hsm hr (kp_regular_of_power hru)

end Langlands.KazhdanPatterson
