import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.ClassFieldTheory.Local.UnramifiedNormMembershipProof
import Langlands.Group.GL.UnramifiedCharacter
import Langlands.LocalField.PadicResidueNormalization
import Langlands.Representation.RankinSelberg.IntegralDeterminant
import Langlands.Representation.Unramified.HeckeOperators

/-! # The unramified determinant weight for cyclic induction -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.Unramified

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]

local notation "TF" => F.canonicalTopologicalData
local notation "TE" => E.canonicalTopologicalData

variable (κ : F.Carrierˣ →* Circle)

/-- The kernel of a character for unramified induction is given by the order modulo the degree. -/
theorem kappa_eq_one_iff_dvd_order
    (he : F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex)
    (hκ : κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier) (a : F.Carrierˣ) :
    κ a = 1 ↔ (Module.finrank F.Carrier E.Carrier : ℤ) ∣ (TF).ord (a : F.Carrier) := by
  rw [← MonoidHom.mem_ker, hκ]
  exact LocalClassField.unramifiedNormMembership p F E TF TE he a

/-- The uniformizer value gives the character on all nonzero elements. -/
theorem kappa_eq_uniformizer_zpow
    (he : F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex)
    (hκ : κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier) (a : F.Carrierˣ) :
    κ a = (κ (TF).uniformizerUnit) ^ (TF).ord (a : F.Carrier) := by
  have hunit : κ (a * (TF).uniformizerUnit ^ (-(TF).ord (a : F.Carrier))) = 1 := by
    apply (kappa_eq_one_iff_dvd_order F E κ he hκ _).mpr
    rw [Units.val_mul, (TF).ord_mul a.ne_zero (Units.ne_zero _)]
    simp only [Units.val_zpow_eq_zpow_val, (TF).uniformizerUnit_val,
      (TF).ord_zpow, (TF).ord_uniformizer, mul_one, add_neg_cancel, dvd_zero]
  rw [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at hunit
  exact hunit

/-- The uniformizer value has exact order the extension degree. -/
theorem orderOf_kappa_uniformizer
    (he : F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex)
    (hκ : κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier) :
    orderOf (κ (TF).uniformizerUnit) = Module.finrank F.Carrier E.Carrier := by
  have hpow (n : ℕ) : (κ (TF).uniformizerUnit) ^ n = 1 ↔ Module.finrank F.Carrier E.Carrier ∣ n := by
    rw [← map_pow κ, kappa_eq_one_iff_dvd_order F E κ he hκ]
    rw [Units.val_pow_eq_pow_val, (TF).uniformizerUnit_val,
      ← zpow_natCast (TF).uniformizer n, (TF).ord_zpow, (TF).ord_uniformizer, mul_one]
    exact Int.natCast_dvd_natCast
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((hpow _).mpr dvd_rfl)
  · exact (hpow _).mp (pow_orderOf_eq_one _)

/-- Triviality on the open valuation-unit group gives continuity of the circle-valued character. -/
theorem continuous_kappa_of_unramified
    (he : F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex)
    (hκ : κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier) :
    Continuous κ := by
  have hle : (TF).ordUnits.ker ≤ κ.ker := by
    intro a ha
    change (TF).ord (a : F.Carrier) = 0 at ha
    exact (kappa_eq_one_iff_dvd_order F E κ he hκ a).mpr (by rw [ha]; exact dvd_zero _)
  have hopen : IsOpen (κ.ker : Set F.Carrierˣ) := by
    apply Subgroup.isOpen_mono hle
    rw [(TF).ker_ordUnits]
    exact (TF).isOpen_ker_normalizedAbsUnits
  apply continuous_of_tendsto_nhds_one κ
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [hopen.mem_nhds κ.ker.one_mem] with a ha
  exact (MonoidHom.mem_ker.mp ha).symm

/-- The determinant weight is trivial on the compact subgroup of the spherical Hecke algebra. -/
theorem kappa_det_eq_one_of_mem_sphericalOpenSubgroup {r : ℕ}
    (he : F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex)
    (hκ : κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier)
    {g : GeneralLinear (r + 1) F.Carrier} (hg : g ∈ sphericalOpenSubgroup F r) :
    (κ.comp GeneralLinear.determinant) g = 1 := by
  apply (kappa_eq_one_iff_dvd_order F E κ he hκ _).mpr
  change g ∈ Conductor.integralSubgroup (TF).Integers r at hg
  have hdet := RankinSelberg.normalizedAbs_det_of_mem_integralSubgroup TF hg
  rw [((TF).ord_eq_zero_iff_normalizedAbs (GeneralLinear.determinant g)).mpr hdet]
  exact dvd_zero _

/-- Upon descent of the resultant multiplied by a unit, only the order of the resultant
enters the second transfer factor. -/
theorem inductionTransferFactorTwo_eq_uniformizer_zpow {d m : ℕ}
    (he : F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex)
    (hκ : κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier)
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (e : E.Carrier)
    (heunit : LocalField.residueNormalizedAbsoluteValue E.Carrier e = 1)
    (γ : GeneralLinear m E.Carrier)
    (ha : ∃ a : F.Carrierˣ, algebraMap F.Carrier E.Carrier (a : F.Carrier) =
      e * cyclicResultantProduct σ d γ) :
    inductionTransferFactorTwo κ σ d e γ =
      ((κ (TF).uniformizerUnit ^ (TE).ord (cyclicResultantProduct σ d γ) : Circle) : ℂ) := by
  classical
  rw [inductionTransferFactorTwo, dite_eq_left ha, kappa_eq_uniformizer_zpow F E κ he hκ]
  let a := ha.choose
  let z := cyclicResultantProduct σ d γ
  have hmap : algebraMap F.Carrier E.Carrier (a : F.Carrier) = e * z := ha.choose_spec
  have hez : e * z ≠ 0 := by
    rw [← hmap]
    exact (map_ne_zero _).mpr a.ne_zero
  have he0 : e ≠ 0 := fun h => hez (by rw [h, zero_mul])
  have hz0 : z ≠ 0 := fun h => hez (by rw [h, mul_zero])
  have heord : (TE).ord e = 0 := by
    apply ((TE).ord_eq_zero_iff_normalizedAbs (Units.mk0 e he0)).mpr
    rw [Units.val_mk0, ← (TE).residueNormalizedAbsoluteValue_eq_normalizedAbs]
    exact heunit
  have h := LocalClassField.ramificationIndex_mul_ord_relative_algebraMap F E TF TE (a : F.Carrier)
  rw [← he, hmap, (TE).ord_mul he0 hz0, heord, zero_add] at h
  have hpos : ((TF).ramificationIndex : ℤ) ≠ 0 := by exact_mod_cast (TF).ramificationIndex_pos.ne'
  rw [mul_left_cancel₀ hpos h.symm]

/-- Normalizations of the character and its determinant pullback used in unramified induction. -/
def CyclicInductionCharacterStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier],
    F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex →
    ∀ κ : F.Carrierˣ →* Circle, κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
      Continuous κ ∧
      orderOf (κ F.canonicalTopologicalData.uniformizerUnit) = Module.finrank F.Carrier E.Carrier ∧
      (∀ a : F.Carrierˣ, κ a = (κ F.canonicalTopologicalData.uniformizerUnit) ^
        F.canonicalTopologicalData.ord (a : F.Carrier)) ∧
      (∀ (r : ℕ) (g : GeneralLinear (r + 1) F.Carrier), g ∈ sphericalOpenSubgroup F r →
        (κ.comp GeneralLinear.determinant) g = 1) ∧
      ∀ (d m : ℕ) (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (e : E.Carrier),
        LocalField.residueNormalizedAbsoluteValue E.Carrier e = 1 →
        ∀ γ : GeneralLinear m E.Carrier,
          (∃ a : F.Carrierˣ, algebraMap F.Carrier E.Carrier (a : F.Carrier) =
            e * cyclicResultantProduct σ d γ) →
          inductionTransferFactorTwo κ σ d e γ =
            ((κ F.canonicalTopologicalData.uniformizerUnit ^
              E.canonicalTopologicalData.ord (cyclicResultantProduct σ d γ) : Circle) : ℂ)

theorem cyclicInductionCharacter : CyclicInductionCharacterStatement.{u, v} := by
  intro p _ F E _ _ _ he κ hκ
  exact ⟨continuous_kappa_of_unramified F E κ he hκ, orderOf_kappa_uniformizer F E κ he hκ,
    kappa_eq_uniformizer_zpow F E κ he hκ,
    fun _ _ => kappa_det_eq_one_of_mem_sphericalOpenSubgroup F E κ he hκ,
    fun _ _ => inductionTransferFactorTwo_eq_uniformizer_zpow F E κ he hκ⟩

end Langlands.BaseChange
