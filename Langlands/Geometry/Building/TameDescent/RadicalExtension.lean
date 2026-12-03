import Langlands.Geometry.Building.TameDescent.RamificationTower
import Langlands.Geometry.Building.SplitTorusValuation
import Langlands.GaloisCohomology.Local.Arithmetic.Extension
import Langlands.LocalField.FiniteExtension
import Mathlib.FieldTheory.SeparableClosure

/-! # Totally tamely ramified local fields from a root of a uniformizer -/

noncomputable section

universe u

open Polynomial Multiplicative
open scoped ValuativeRel
open Langlands.GaloisCohomology.Local
open Langlands.GroupScheme
open Langlands.LocalField

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "Ω" => SeparableClosure F

private theorem exists_uniformizer_root {e : ℕ} (htame : ¬ ringChar 𝓀[F] ∣ e) :
    ∃ α : Ω, α ^ e = algebraMap F Ω (uniformizer F) := by
  have he : 0 < e := Nat.pos_of_ne_zero (fun he => htame (he ▸ dvd_zero _))
  have heF : (e : F) ≠ 0 := by
    intro h
    apply htame
    apply ringChar.dvd
    have hInteger : (e : 𝒪[F]) = 0 := by
      apply Subtype.ext
      simpa only [Subring.coe_natCast, Subring.coe_zero] using h
    exact_mod_cast congrArg (IsLocalRing.residue 𝒪[F]) hInteger
  have heΩ : (e : Ω) ≠ 0 := by
    rw [← map_natCast (algebraMap F Ω)]
    simpa only [map_zero] using (algebraMap F Ω).injective.ne heF
  let a := algebraMap F Ω (uniformizer F)
  have ha : a ≠ 0 := by
    simpa only [map_zero] using (algebraMap F Ω).injective.ne (uniformizer_ne_zero F)
  obtain ⟨α, hα⟩ := IsSepClosed.exists_root (X ^ e - C a)
    (by rw [degree_X_pow_sub_C he]; exact_mod_cast he.ne')
    (separable_X_pow_sub_C a heΩ ha)
  exact ⟨α, sub_eq_zero.mp (by simpa only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C]
    using hα)⟩

/-- In the separable closure of a nonarchimedean local field, adjoining an `e`-th
root of a uniformizer for `e` prime to the residue characteristic gives a
local extension of degree and ramification index `e`, with residue degree one. -/
def TameRadicalLocalExtensionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (e : ℕ), ¬ ringChar 𝓀[F] ∣ e →
    ∃ (L : IntermediateField F (SeparableClosure F)) (_ : FiniteDimensional F L),
      letI := FiniteExtension.normedField F L
      letI := FiniteExtension.valuativeRel F L
      letI := FiniteExtension.isLocalField F L
      letI := spectral_valuativeExtension F L
      letI := valuation_hasExtension F L
      Module.finrank F L = e ∧ IsRamificationIndex F L e ∧
      (𝓂[L] : Ideal 𝒪[L]).inertiaDeg 𝒪[F] = 1 ∧
      ∃ β : L, β ^ e = algebraMap F L (uniformizer F) ∧ FML.ord L β = 1 ∧
        L = IntermediateField.adjoin F {(β : SeparableClosure F)}

theorem tameRadicalLocalExtension : TameRadicalLocalExtensionStatement.{u} := by
  intro F _ _ _ _ e htame
  have he : 0 < e := Nat.pos_of_ne_zero (fun he => htame (he ▸ dvd_zero _))
  obtain ⟨α, hα⟩ := exists_uniformizer_root F htame
  let L := IntermediateField.adjoin F {α}
  have hInt : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  let : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hInt
  let := FiniteExtension.normedField F L
  let := FiniteExtension.valuativeRel F L
  let := FiniteExtension.isLocalField F L
  let := spectral_valuativeExtension F L
  let := valuation_hasExtension F L
  let : Module.Finite 𝒪[F] 𝒪[L] :=
    LocalFieldTheory.localCompleteDVF_integerRing_moduleFinite F L
  refine ⟨L, inferInstance, ?_⟩
  let β : L := IntermediateField.AdjoinSimple.gen F α
  have hβ : β ^ e = algebraMap F L (uniformizer F) := Subtype.ext hα
  have hβ₀ : β ≠ 0 := by
    intro h
    rw [h, zero_pow he.ne'] at hβ
    exact (map_ne_zero_iff _ (algebraMap F L).injective).mpr (uniformizer_ne_zero F) hβ.symm
  let b := Units.mk0 β hβ₀
  have hb : b ^ e = Units.map (algebraMap F L).toMonoidHom (SplitTorusValuation.uniformizerUnit F) :=
    Units.ext hβ
  let d := (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[F]
  let f := (𝓂[L] : Ideal 𝒪[L]).inertiaDeg 𝒪[F]
  have hdegree : d * f = Module.finrank F L := by
    have equ := LocalFieldTheory.maximalIdeal_ramificationIdx_mul_inertiaDeg_eq_finrank F L
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (IsDiscreteValuationRing.not_a_field 𝒪[F])]
      at equ
    exact equ
  have hdim : Module.finrank F L ≤ e := by
    rw [IntermediateField.adjoin.finrank hInt]
    have hroot : aeval α (X ^ e - C (uniformizer F)) = 0 := by
      simpa only [map_sub, map_pow, aeval_X, aeval_C] using sub_eq_zero.mpr hα
    simpa only [natDegree_X_pow_sub_C] using
      natDegree_le_of_dvd (minpoly.dvd F α hroot) (monic_X_pow_sub_C (uniformizer F) he.ne').ne_zero
  have hdf : 0 < d * f := by rw [hdegree]; exact Module.finrank_pos
  have hd : 0 < d := Nat.pos_of_ne_zero (fun h => hdf.ne' (by rw [h, zero_mul]))
  have hf : 0 < f := Nat.pos_of_ne_zero (fun h => hdf.ne' (by rw [h, mul_zero]))
  have hde : d ≤ e := (Nat.le_mul_of_pos_right d hf).trans (hdegree.trans_le hdim)
  have horder := isRamificationIndex_integerRing F L (SplitTorusValuation.uniformizerUnit F)
  rw [← hb] at horder
  change ((Plancherel.fieldOrderUnits L (b ^ e)).toAdd : ℝ) =
    (d : ℝ) * ((Plancherel.fieldOrderUnits F (SplitTorusValuation.uniformizerUnit F)).toAdd : ℝ)
    at horder
  rw [map_pow, Int.toAdd_pow, SplitTorusValuation.fieldOrderUnits_uniformizerUnit,
    Int.cast_one, mul_one] at horder
  let v : ℤ := (Plancherel.fieldOrderUnits L b).toAdd
  have hprod : v * (e : ℤ) = d := by exact_mod_cast horder
  have heZ : (0 : ℤ) < e := by exact_mod_cast he
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hv : 0 < v := (mul_pos_iff_of_pos_right heZ).mp (hprod ▸ hdZ)
  have hv₁ : v = 1 := by
    have h := (mul_le_mul_iff_of_pos_right heZ).mp
      (show v * (e : ℤ) ≤ 1 * (e : ℤ) by rw [hprod, one_mul]; exact_mod_cast hde)
    omega
  have hdeq : d = e := by rw [hv₁, one_mul] at hprod; exact_mod_cast hprod.symm
  have hdimeq : Module.finrank F L = e :=
    hdim.antisymm (hdeq ▸ ((Nat.le_mul_of_pos_right d hf).trans_eq hdegree))
  have hfeq : f = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [mul_one, hdegree, hdimeq, hdeq]
  refine ⟨hdimeq, hdeq ▸ isRamificationIndex_integerRing F L, hfeq, β, hβ, ?_, rfl⟩
  exact (Plancherel.fieldOrderUnits_ord L b).trans
    (congrArg (fun k : ℤ => (k : WithTop ℤ)) hv₁)

/-- Odd tame degrees coprime to a given positive degree are unbounded. -/
theorem exists_large_tame_odd_coprime (E d : ℕ) (hd : 0 < d) :
    ∃ e ≥ E, Odd e ∧ ¬ ringChar 𝓀[F] ∣ e ∧ e.Coprime d := by
  let p := ringChar 𝓀[F]
  have hp : p.Prime := CharP.prime_ringChar 𝓀[F]
  let m := (2 * p) * d
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hp.pos) hd
  let e := E * m + 1
  have hecop : e.Coprime m :=
    (Nat.coprime_mul_right_add_left 1 m E).2 (Nat.coprime_one_left m)
  have hpd : p ∣ m := (dvd_mul_left p 2).trans (dvd_mul_right (2 * p) d)
  have hdd : d ∣ m := dvd_mul_left d (2 * p)
  refine ⟨e, (Nat.le_mul_of_pos_right E hm).trans (Nat.le_succ _), ?_, ?_,
    hecop.coprime_dvd_right hdd⟩
  · apply odd_iff_exists_bit1.mpr
    exact ⟨E * p * d, by dsimp only [e, m]; ring⟩
  · exact hp.coprime_iff_not_dvd.mp (hecop.coprime_dvd_right hpd).symm

end Langlands.Geometry.Building
