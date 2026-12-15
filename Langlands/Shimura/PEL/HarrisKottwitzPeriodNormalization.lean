import Langlands.Shimura.PEL.HarrisKottwitzDualPeriodUnit
import Langlands.Shimura.PEL.HarrisKottwitzPeriodVirtualFrame
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFramePolarization
import Langlands.AbelianScheme.Tate.PrimeLocalizedHom

/-! # The period form and the prime-local multiplier -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.PrimeLocalIntegers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF'
open VirtualDatum
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k

/-- The Witt unit contributed by the prime-local part of the virtual multiplier. -/
def wittMultiplier (k : Type) [Field k] [CharP k p] (u : (PrimeLocalIntegers p)ˣ) :
    (WittVector p k)ˣ :=
  Units.map ((DieudonneModule.padicToWitt p k).comp (toPadicInt p)).toMonoidHom u

omit [PerfectRing k p] in
theorem wittMultiplier_val (u : (PrimeLocalIntegers p)ˣ) :
    algebraMap W L (wittMultiplier k u).val = (toRat p u.val : L) := by
  change DieudonneModule.padicIntToWittFraction p k (toPadicInt p u.val) = _
  rw [← DieudonneModule.padicToWittFraction_algebraMap, algebraMap_toPadicInt,
    eq_ratCast, map_ratCast]

theorem wittMultiplier_fixed (u : (PrimeLocalIntegers p)ˣ) :
    σ (algebraMap W L (wittMultiplier k u).val) = algebraMap W L (wittMultiplier k u).val := by
  rw [wittMultiplier_val, map_ratCast]

variable [IsAlgClosed k] {J : Type} [Field J] [Algebra J (FractionRing (WittVector p k))]
  {P : Prerequisites.{0}} {B : AbelianScheme (Spec (CommRingCat.of k))} {Y : DualWitness B}
  (Δ : VirtualDieudonne p k)
  (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)
  (μ : Hom0 B (Y.dual P)) (t : End0 B)
  (r : ℕ) (hr : 0 < r) (u : (PrimeLocalIntegers p)ˣ)
  (hJ : ∀ a : J, (WittVector.FractionRing.frobenius p k)^[r]
    (algebraMap J (FractionRing (WittVector p k)) a) = algebraMap J (FractionRing (WittVector p k)) a)
local notation "M" => Δ.realization.obj (B.pDivisibleGroup p)
local notation "F" => crystalF M
local notation "H" => frameOperator (Δ := Δ) i μ
local notation "π" => Δ.pull p k B B t.asHom
local notation "d" => periodUnit r hr (wittMultiplier k u)
local notation "δ" => Units.map (algebraMap W L).toMonoidHom d

/-- Normalize the pairing by a Witt unit and descend its one-step factor. -/
theorem normalizedPeriodForm (hi : IsWeilDual B Y Δ i)
    (ht : Y.rationalPullback P Y t.asHom μ = (virtualMultiplier r u : ℚ) • μ)
    (hfix : ∀ z, (σ)^[r] z = z → ∃ a : J, algebraMap J L a = z) :
    Nonempty (FixedForm F π r hJ H δ) ∧
      ∃ c : J, algebraMap J L c = (δ).val / σ (δ).val ∧ (p : J) * c ≠ 0 := by
  let : CharZero L := charZero_of_injective_ringHom (DieudonneModule.padicToWittFraction p k).injective
  have hd : algebraMap W L (wittMultiplier k u).val * (σ)^[r] (δ).val = (δ).val :=
    periodUnit_spec r hr (wittMultiplier k u)
  constructor
  · refine nonempty_fixedForm F π r hJ H p _ δ ?_ ?_ hfix hd
    · intro l
      exact frameOperator_frobenius (Δ := Δ) i μ l (dualF F l) (dualF_eval F l)
    · intro l
      have he := frameOperator_similitude (Δ := Δ) i μ hi t.asHom _ ht l
      change _ = (((p : ℚ) ^ r * toRat p u.val : ℚ) : L) • H l at he
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, ← wittMultiplier_val] at he
      exact he
  · obtain ⟨c,hc⟩ := exists_step_factor r _ δ hfix (wittMultiplier_fixed u) hd
    refine ⟨c,hc,?_⟩
    intro h
    have he := congrArg (algebraMap J L) h
    rw [map_mul, map_zero, map_natCast, hc] at he
    exact (mul_ne_zero (show (p : L) ≠ 0 from Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (div_ne_zero (δ).ne_zero ((map_ne_zero_iff (σ) (σ).injective).mpr (δ).ne_zero))) he

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
