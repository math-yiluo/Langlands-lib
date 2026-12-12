import Langlands.BaseChange.Unitary.CompletedSimilitudeTorusFixed
import Langlands.BaseChange.Unitary.FrobeniusCompletionTwist

/-!
# The integral level of the completed similitude torus

Coordinatewise integral units form a stable subgroup of the completed torus.
The Lang equations for the cyclic shift and its degree power reduce to the
corresponding positive powers of Frobenius at the wrap.
-/

open Topology ValuativeRel Langlands.LocalGalois.Separable.UnramifiedCompletion
open Langlands.GroupTheory (LangSurjective)

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "R" => Integers F
local notation "Kc" => FractionRing (Integers F)

private def completedUnitMap : Rˣ →* Kcˣ :=
  Units.map (algebraMap R Kc).toMonoidHom

variable {n m : ℕ}

local notation "T" => (Fin n → Kcˣ) × Kcˣ
local notation "TI" => (Fin n → Rˣ) × Rˣ
local notation "ι" => Fin (m + 1)

/-- Include the product of integral diagonal units and multipliers in the fraction field torus. -/
def completedTorusIntegralMap : (ι → TI) →* (ι → T) :=
  MonoidHom.pi fun i =>
    ((MonoidHom.pi fun k : Fin n => (completedUnitMap F).comp (Pi.evalMonoidHom _ k)).prodMap
      (completedUnitMap F)).comp (Pi.evalMonoidHom _ i)

local notation "φ" =>
  Units.mapEquiv (RingEquiv.toMulEquiv (fractionArithmeticFrobenius F))

private theorem completedUnitMap_frobenius (u : Rˣ) :
    φ (completedUnitMap F u) = completedUnitMap F (integerUnitFrobenius F u) :=
  Units.ext (fractionArithmeticFrobenius_algebraMap F (u : R))

private theorem completedTorusIntegralMap_shift (exchanges : Bool) (x : ι → TI) :
    cyclicLangShift (similitudeTorusFrobenius φ exchanges) (completedTorusIntegralMap F x) =
      completedTorusIntegralMap F
        (cyclicLangShift (similitudeTorusFrobenius (integerUnitFrobenius F) exchanges) x) := by
  let f (u : TI) : T := (fun k => completedUnitMap F (u.1 k), completedUnitMap F u.2)
  let ψ := similitudeTorusFrobenius (n := n) (integerUnitFrobenius F) exchanges
  have hw (u : TI) :
      similitudeTorusFrobenius φ exchanges (f u) = f (ψ u) := by
    cases exchanges
    · exact Prod.ext (funext fun k => completedUnitMap_frobenius F (u.1 k))
        (completedUnitMap_frobenius F u.2)
    · refine Prod.ext (funext fun k => ?_) (completedUnitMap_frobenius F u.2)
      change φ (completedUnitMap F u.2) * (φ (completedUnitMap F (u.1 k.rev)))⁻¹ =
        completedUnitMap F
          (integerUnitFrobenius F u.2 * (integerUnitFrobenius F (u.1 k.rev))⁻¹)
      simp only [completedUnitMap_frobenius, map_mul, map_inv]
  funext i
  change cyclicLangShift (similitudeTorusFrobenius φ exchanges) (completedTorusIntegralMap F x) i =
    f (cyclicLangShift ψ x i)
  induction i using Fin.lastCases with
  | last =>
    simp only [cyclicLangShift_last]
    exact hw (x 0)
  | cast j =>
    simp only [cyclicLangShift_castSucc]
    rfl

set_option maxHeartbeats 600000 in
/-- The Kottwitz level on the completed torus for a cycle of unramified field factors. -/
def completedTorusLevel (n m d l : ℕ) (hl : (m + 1) * d = l) (hd : 0 < d)
    (exchanges : Bool) : KottwitzLevel (Fin (m + 1) → (Fin n → Kcˣ) × Kcˣ) := by
  let σ : MulAut (Fin (m + 1) → (Fin n → Kcˣ) × Kcˣ) :=
    cyclicLangShift (similitudeTorusFrobenius φ exchanges)
  let φI : MulAut ((Fin n → Rˣ) × Rˣ) :=
    similitudeTorusFrobenius (integerUnitFrobenius F) exchanges
  let σI := cyclicLangShift (m := m) φI
  let i := completedTorusIntegralMap F (n := n) (m := m)
  have h (x) : σ (i x) = i (σI x) := completedTorusIntegralMap_shift F exchanges x
  have hp (j : ℕ) (x) : (σ ^ j) (i x) = i ((σI ^ j) x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ' σ, pow_succ' σI]
      change σ ((σ ^ j) (i x)) = i (σI ((σI ^ j) x))
      exact (congrArg σ ih).trans (h _)
  have hs (x) : σ x ∈ i.range ↔ x ∈ i.range := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨σI.symm y, σ.injective
        ((h (σI.symm y)).trans ((congrArg i (σI.apply_symm_apply y)).trans hy))⟩
    · rintro ⟨y, rfl⟩
      exact ⟨σI y, (h y).symm⟩
  have hwrap (j : ℕ) (hj : 0 < j) : LangSurjective (φI ^ j : MulAut _) := by
    obtain ⟨hn, hr⟩ := langSurjective_similitudeTorusFrobenius F (Fin.rev : Fin n → Fin n)
      Fin.rev_rev j hj
    cases exchanges
    · exact hn
    · exact hr
  refine ⟨σ, l, hl ▸ Nat.mul_pos (Nat.succ_pos m) hd, i.range, hs, ?_, ?_⟩
  · refine langSurjective_of_intertwining i.rangeRestrict i.rangeRestrict_surjective
      (fun x => Subtype.ext (h x)) ?_
    exact langSurjective_cyclicLangShift φI (by simpa only [pow_one] using hwrap 1 Nat.one_pos)
  · refine langSurjective_of_intertwining i.rangeRestrict i.rangeRestrict_surjective
      (fun x => Subtype.ext (hp l x)) ?_
    rw [← hl]
    exact langSurjective_cyclicLangShift_pow_full_turn φI d (hwrap d hd)

variable [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

private theorem mem_range_completedUnitMap (u : Kcˣ) :
    u ∈ Set.range (completedUnitMap F) ↔ frobeniusCompletionValuation F (u : Kc) = 1 := by
  let w := frobeniusCompletionValuation F
  constructor
  · rintro ⟨z, rfl⟩
    have hz : w (completedUnitMap F z : Kc) ≤ 1 :=
      (frobeniusCompletionValuation_le_one F _).mpr ⟨z, rfl⟩
    have hi : w ((completedUnitMap F z)⁻¹ : Kcˣ).val ≤ 1 :=
      (frobeniusCompletionValuation_le_one F _).mpr ⟨(z⁻¹ : Rˣ), rfl⟩
    apply le_antisymm hz
    have hm := mul_le_mul_of_nonneg_right hi (zero_le : 0 ≤ w (completedUnitMap F z : Kc))
    rw [← map_mul, Units.inv_mul, map_one, one_mul] at hm
    exact hm
  · intro hu
    have hv : w (u : Kc) ≤ 1 := hu.le
    have hi : w ((u⁻¹ : Kcˣ) : Kc) ≤ 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
    obtain ⟨a, ha⟩ := (frobeniusCompletionValuation_le_one F _).mp hv
    obtain ⟨b, hb⟩ := (frobeniusCompletionValuation_le_one F _).mp hi
    have hf := IsFractionRing.injective R Kc
    have hab : a * b = 1 := hf (by rw [map_mul, ha, hb, Units.mul_inv, map_one])
    refine ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, Units.ext ha⟩

/-- Integral membership is the unit-valuation condition in every coordinate. -/
theorem mem_range_completedTorusIntegralMap (x : ι → T) :
    x ∈ (completedTorusIntegralMap F).range ↔
      ∀ i, (∀ k, frobeniusCompletionValuation F ((x i).1 k : Kc) = 1) ∧
        frobeniusCompletionValuation F ((x i).2 : Kc) = 1 := by
  constructor
  · rintro ⟨z, rfl⟩ i
    exact ⟨fun k => (mem_range_completedUnitMap F _).mp ⟨(z i).1 k, rfl⟩,
      (mem_range_completedUnitMap F _).mp ⟨(z i).2, rfl⟩⟩
  · intro h
    choose a ha using fun i k => (mem_range_completedUnitMap F ((x i).1 k)).mpr ((h i).1 k)
    choose b hb using fun i => (mem_range_completedUnitMap F ((x i).2)).mpr (h i).2
    exact ⟨fun i => (a i, b i), funext fun i => Prod.ext (funext (ha i)) (hb i)⟩

local instance torusLevelCompletionRel : ValuativeRel Kc := frobeniusCompletionValuativeRel F
local instance torusLevelCompletionTopology : TopologicalSpace Kc := frobeniusCompletionTopology F
local instance torusLevelCompletionValuativeTopology : IsValuativeTopology Kc :=
  frobeniusCompletion_isValuativeTopology F

/-- Arithmetic Frobenius on the completed torus level is continuous. -/
theorem continuous_completedTorusLevel_frobenius (d l : ℕ) (hl : (m + 1) * d = l) (hd : 0 < d)
    (exchanges : Bool) :
    Continuous (completedTorusLevel F n m d l hl hd exchanges).σ := by
  apply continuous_cyclicLangShift
  have hφ : Continuous φ := Units.continuous_map
    (f := (fractionArithmeticFrobenius F).toRingHom.toMonoidHom) (continuous_fractionArithmeticFrobenius F)
  have hc : Continuous (similitudeTorusCoefficients (I := Fin n) φ) :=
    (continuous_pi fun k => hφ.comp ((continuous_apply k).comp continuous_fst)).prodMk
      (hφ.comp continuous_snd)
  have hr : Continuous (similitudeTorusReversal (U := Kcˣ) (Fin.rev : Fin n → Fin n) Fin.rev_rev) :=
    (continuous_pi fun k => continuous_snd.mul (((continuous_apply k.rev).comp continuous_fst).inv)).prodMk
      continuous_snd
  cases exchanges
  · exact hc
  · exact hr.comp hc

end Langlands.BaseChange.Unitary
