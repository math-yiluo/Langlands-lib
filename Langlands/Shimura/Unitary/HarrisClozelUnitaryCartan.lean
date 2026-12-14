import Langlands.Shimura.Unitary.UnitaryRestrictedSphericalMatchingReduction
import Langlands.Shimura.Unitary.UnitaryCartanLift
import Langlands.Shimura.Satake.ChartCartanDatum

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open NumberField Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Valued

namespace Langlands.Shimura.CentralSimpleUnitaryData
open KottwitzUnramified KottwitzUnramified.Satake SatakeAlgebra LevelHecke

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {p : Langlands.Global.FinitePlace ℚ} {n : ℕ}
  {A : Type} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A n} (c : UnramifiedChart D.toSecondKindInvolution p n)
  (hp : IsUnramifiedAt p K)

local notation "U" => PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (Sum.inr p)
local notation "G" => LocalPoints D.toSecondKindInvolution p
local notation "J" => unitaryLevel c
local notation "j" => D.unitaryLocalInclusion p
local notation "M" => AlgebraInvolution.Points.multiplier D.rationalInvolution (p.adicCompletion ℚ)
local notation "Λ₀" => unitaryCocharacters E K p n
local notation "hn" => Nat.zero_lt_of_lt D.rank_gt_one

include hp in
/-- The diagonal torus inside the level realizes every multiplier of the level. -/
theorem exists_torus_level_multiplier {k : G} (hk : k ∈ c.level) :
    ∃ u : c.torus, u.1 ∈ c.level ∧ M u.1 = M k := by
  let t := c.multiplierTorusPoint k
  have ht : M t.1 = M k := rfl
  have hm := torusValAux_multiplier_eq_zero c hp hn t (by rw [ht, level_multiplier_valuation c hn hk])
  obtain ⟨u, hu, htu⟩ := torusValAux_spec c hp t
  refine ⟨u, hu, ?_⟩
  rw [← ht]
  conv_rhs => rw [htu]
  rw [Subgroup.coe_mul, map_mul]
  change M u.1 = (rationalPrimeUnit p ^ (torusValAux c hp t).1.2) * M u.1
  rw [hm, zpow_zero, one_mul]

include hp in
/-- Cartan decomposition on the unitary group with dominant cocharacters of
multiplier exponent zero. -/
theorem exists_unitary_cartan (x : U) :
    ∃ m : Λ₀, m.1 ∈ dominant E K p n ∧ ∃ a ∈ J, ∃ b ∈ J,
      x = a * (unitaryCocharPoint c m.1 m.2).1 * b := by
  obtain ⟨d, hd, k, hk, l, hl, hx⟩ := exists_cartan c hp (j x)
  let t := c.cocharPoint d
  have hM : M k * M t.1 * M l = 1 := by
    rw [← map_mul, ← map_mul, ← hx, D.unitaryLocalInclusion_multiplier]
  have ht : M t.1 = M (k⁻¹ * l⁻¹) := by
    rw [map_mul, map_inv, map_inv]
    calc
      M t.1 = (M k)⁻¹ * (M k * M t.1 * M l) * (M l)⁻¹ := by group
      _ = _ := by rw [hM, mul_one]
  have hm : d.1.2 = 0 := by
    have hv := torusValAux_multiplier_eq_zero c hp hn t (by
      rw [ht, level_multiplier_valuation c hn (mul_mem (inv_mem hk) (inv_mem hl))])
    rwa [torusValAux_eq c hp hn (t := t) (u := 1) (m := d) (one_mem _) (mul_one _).symm] at hv
  have ht1 : M t.1 = 1 := by
    change rationalPrimeUnit p ^ d.1.2 = 1
    rw [hm, zpow_zero]
  obtain ⟨u, hu, hum⟩ := exists_torus_level_multiplier c hp hk
  have ha : M (k * u.1⁻¹) = 1 := by rw [map_mul, map_inv, hum, mul_inv_cancel]
  have hb : M (u.1 * l) = 1 := by rw [ht1, mul_one] at hM; rw [map_mul, hum, hM]
  refine ⟨⟨d, hm⟩, hd, D.unitaryLocalLift p _ ha, ?_, D.unitaryLocalLift p _ hb, ?_, ?_⟩
  · rw [mem_unitaryLevel, unitaryLocalInclusion_lift]
    exact mul_mem hk (inv_mem hu)
  · rw [mem_unitaryLevel, unitaryLocalInclusion_lift]
    exact mul_mem hu hl
  · apply D.unitaryLocalInclusion_injective p
    rw [map_mul, map_mul, unitaryLocalInclusion_lift, unitaryLocalInclusion_lift,
      unitaryLocalInclusion_cocharPoint c d hm, hx]
    change k * t.1 * l = k * u.1⁻¹ * t.1 * (u.1 * l)
    have he : u.1 * t.1 = t.1 * u.1 := congrArg Subtype.val (torus_mul_comm c u t)
    rw [← mul_assoc, mul_assoc (k * u.1⁻¹), ← he]
    group

/-- Restrict the dominance order and its Iwasawa bound from the similitude chart. -/
def unitaryCartanDatum : CartanDatum (unitaryChartValuation c hp) where
  D := {m | m.1 ∈ dominant E K p n}
  le a b := dominanceLe E K p n a.1 b.1
  le_refl _ := dominanceLe_refl _
  le_trans _ _ _ := dominanceLe_trans _ _ _
  le_antisymm _ _ h h' := Subtype.ext (dominanceLe_antisymm _ _ h h')
  finite_le m := (finite_dominant_le m.1).preimage Subtype.val_injective.injOn
  t m := (unitaryCocharPoint c m.1 m.2).1
  val_t m _ := by
    apply Subtype.ext
    rw [unitaryChartValuation_coe, unitaryLocalInclusion_cocharPoint c m.1 m.2]
    exact chartValuation_cocharPoint c hp hn m.1
  cover q := by
    obtain ⟨m, hm, k, hk, l, hl, hx⟩ := exists_unitary_cartan c hp (Quotient.out q)
    refine ⟨m, hm, ⟨⟨k, hk⟩, ?_⟩⟩
    rw [← QuotientGroup.out_eq' q, hx, QuotientGroup.mk_mul_of_mem _ hl]
  le_of_mem m hm q hq := by
    obtain ⟨k, rfl⟩ := hq
    rw [IwasawaValuation.coset_mk, unitaryChartValuation_coe, map_mul,
      unitaryLocalInclusion_cocharPoint c m.1 m.2]
    exact chartValuation_dominanceLe c hp hn hm k.2
  finite_cosets m _ := by
    let : DiscreteTopology (U ⧸ J) := QuotientGroup.discreteTopology (unitaryLevel_isOpen c)
    let t := (unitaryCocharPoint c m.1 m.2).1
    let f : U → U ⧸ J := fun k => ↑(k * t)
    have hcont : Continuous f := QuotientGroup.continuous_mk.comp (continuous_mul_const t)
    exact ((unitaryLevel_isCompact c).image hcont).finite_of_discrete.subset
      (fun _ ⟨k, h⟩ => ⟨k.1, k.2, h⟩)

theorem unitarySatake_injective : Function.Injective ((unitaryChartValuation c hp).satake ℂ) :=
  (unitaryCartanDatum c hp).satake_injective ℂ

theorem unitaryHecke_mul_comm (a b : LevelHeckeAlgebra ℂ (unitaryLevel c))
    (hunr : IsUnramifiedAt p K) : a * b = b * a := by
  apply unitarySatake_injective c hunr
  rw [map_mul, map_mul, mul_comm]

end Langlands.Shimura.CentralSimpleUnitaryData
