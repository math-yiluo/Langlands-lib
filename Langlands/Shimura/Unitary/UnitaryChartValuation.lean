import Langlands.Shimura.Unitary.UnitaryChartIwasawa
import Langlands.Shimura.Unitary.UnitaryRestrictedSphericalMatchingReduction

/-! # The Iwasawa valuation on the unitary chart

The chart Iwasawa valuation restricts to the local unitary group with values in the
cocharacters of multiplier exponent zero. This restriction defines the unitary chart
Satake transform. See `UnitaryChartValuation.md`.
-/

noncomputable section

open NumberField
open scoped CategoryTheory.MonObj Valued

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.KottwitzUnramified.Satake
open Langlands.Shimura.SatakeAlgebra Langlands.Shimura.LevelHecke

variable (E K : Type) [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  (p : Langlands.Global.FinitePlace ℚ) (n : ℕ)

omit [NumberField E] in
/-- The unitary cocharacters are the chart cocharacters of multiplier exponent zero. -/
abbrev unitaryCocharacters : AddSubgroup (localCocharacters E K p n) :=
  (show localCocharacters E K p n →+ ℤ from
    { toFun := fun m => m.1.2
      map_zero' := rfl
      map_add' := fun _ _ => rfl }).ker

variable {E K p n} in
/-- The inclusion of the degree-zero group algebra into the full cocharacter algebra. -/
def unitaryCocharacterAlgebraInclusion :
    AddMonoidAlgebra ℂ (unitaryCocharacters E K p n) →ₐ[ℂ]
      AddMonoidAlgebra ℂ (localCocharacters E K p n) :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (unitaryCocharacters E K p n).subtype

variable {E K p n} {A : Type}
  [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A n} (c : UnramifiedChart D.toSecondKindInvolution p n)

local notation "U" => PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (Sum.inr p)
local notation "Λ₀" => unitaryCocharacters E K p n

omit [IsScalarTower E K A] in
private theorem unitaryTorusInclusion_injective : Function.Injective (unitaryTorusInclusion c) :=
  fun _ _ h => Subtype.ext (D.unitaryLocalInclusion_injective p (congrArg Subtype.val h))

private theorem unitaryTorusInclusion_cocharPoint (m : Λ₀) :
    unitaryTorusInclusion c (unitaryCocharPoint c m.1 m.2) =
      c.cocharHom (Multiplicative.ofAdd m.1) :=
  Subtype.ext (unitaryLocalInclusion_cocharPoint c m.1 m.2)

/-- Evaluate a unitary cocharacter at the rational prime. -/
def unitaryCocharHom : Multiplicative Λ₀ →* unitaryTorus c where
  toFun m := unitaryCocharPoint c m.toAdd.1 m.toAdd.2
  map_one' := by
    apply unitaryTorusInclusion_injective c
    calc
      _ = c.cocharHom 1 := unitaryTorusInclusion_cocharPoint c 0
      _ = 1 := c.cocharHom.map_one
      _ = _ := (unitaryTorusInclusion c).map_one.symm
  map_mul' m m' := by
    apply unitaryTorusInclusion_injective c
    rw [unitaryTorusInclusion_cocharPoint c (m * m').toAdd, (unitaryTorusInclusion c).map_mul,
      unitaryTorusInclusion_cocharPoint c m.toAdd, unitaryTorusInclusion_cocharPoint c m'.toAdd]
    exact c.cocharHom.map_mul (Multiplicative.ofAdd m.toAdd.1) (Multiplicative.ofAdd m'.toAdd.1)

variable (hp : IsUnramifiedAt p K)

local notation "ν" => chartValuation c hp (Nat.zero_lt_of_lt D.rank_gt_one)

private theorem unitaryChartVal_multiplier (g : U) :
    (ν (D.unitaryLocalInclusion p g)).1.2 = 0 := by
  let j := D.unitaryLocalInclusion p
  obtain ⟨k, hk, hgk⟩ := unitary_exists_mul_mem_borel c hp g
  have hB : j g * j k ∈ c.borel := by
    rw [← map_mul]
    exact hgk
  rw [chartValuation_apply, chartVal_eq c hp _ hk hB]
  let t := c.torusProjection ⟨j g * j k, hB⟩
  apply torusValAux_multiplier_eq_zero c hp (Nat.zero_lt_of_lt D.rank_gt_one) t
  change Valued.v (AlgebraInvolution.Points.multiplier D.rationalInvolution
    (p.adicCompletion ℚ) (D.unitaryLocalInclusion p g * D.unitaryLocalInclusion p k) :
    p.adicCompletion ℚ) = 1
  rw [← map_mul, D.unitaryLocalInclusion_multiplier, Units.val_one, map_one]

/-- The Iwasawa valuation on local unitary points, with the unitary cocharacter lattice
as its codomain. -/
def unitaryChartValuation : IwasawaValuation (unitaryLevel c) (unitaryBorel c) Λ₀ where
  toFun g := ⟨ν (D.unitaryLocalInclusion p g), unitaryChartVal_multiplier c hp g⟩
  map_mul_mem g k hk := Subtype.ext (by
    change ν (D.unitaryLocalInclusion p (g * k)) = _
    rw [map_mul, (ν).map_mul_mem _ _ hk])
  map_mem_mul b g hb := Subtype.ext (by
    change ν (D.unitaryLocalInclusion p (b * g)) = _
    rw [map_mul, (ν).map_mem_mul _ _ hb]
    rfl)
  exists_mul_eq g := by
    obtain ⟨k, hk, hb⟩ := unitary_exists_mul_mem_borel c hp g
    exact ⟨g * k, hb, k⁻¹, inv_mem hk, mul_inv_cancel_right _ _⟩

/-- Forgetting the zero multiplier exponent recovers the similitude chart valuation. -/
theorem unitaryChartValuation_coe (g : U) :
    (unitaryChartValuation c hp g).1 = ν (D.unitaryLocalInclusion p g) := rfl

/-- On the Borel subgroup the unitary chart valuation comes from the diagonal part. -/
theorem unitaryChartValuation_borel (b : unitaryBorel c) :
    (unitaryChartValuation c hp b.1).1 =
      torusValAux c hp (unitaryTorusInclusion c (unitaryTorusProjection c b)) := by
  let : Module.Finite ℚ A := D.finite_rat
  rw [unitaryChartValuation_coe, chartValuation_apply, chartVal_of_mem_borel c hp _ b.2,
    unitaryTorusInclusion_unitaryTorusProjection]
  rfl

/-- An unramified character at a Borel point is read from its unitary Iwasawa valuation. -/
theorem unitaryChar_borelVal (ξ : unitaryTorus c →* ℂˣ)
    (hξ : IsUnitaryUnramifiedCharacter c ξ) (b : unitaryBorel c) :
    ξ (unitaryCocharHom c (Multiplicative.ofAdd (unitaryChartValuation c hp b.1))) =
      ξ (unitaryTorusProjection c b) := by
  let m := unitaryChartValuation c hp b.1
  let t := unitaryTorusProjection c b
  let j := unitaryTorusInclusion c
  let multiplier := AlgebraInvolution.Points.multiplier D.rationalInvolution (p.adicCompletion ℚ)
  obtain ⟨u, hu, htu⟩ := torusValAux_spec c hp (j t)
  have hm : m.1 = torusValAux c hp (j t) := unitaryChartValuation_borel c hp b
  have hm₀ : m.1.1.2 = 0 := m.2
  rw [← hm] at htu
  have hu₁ : multiplier u.1 = 1 := by
    have h := congrArg (fun x : c.torus => multiplier x.1) htu
    rw [Subgroup.coe_mul, map_mul] at h
    change 1 = (rationalPrimeUnit p ^ m.1.1.2) * multiplier u.1 at h
    rwa [hm₀, zpow_zero, one_mul, eq_comm] at h
  let u₀ := unitaryTorusLift c u hu₁
  have htu₀ : t = unitaryCocharHom c (Multiplicative.ofAdd m) * u₀ := by
    apply unitaryTorusInclusion_injective c
    rw [map_mul]
    change j t = j (unitaryCocharPoint c m.1 m.2) * j u₀
    rw [unitaryTorusInclusion_cocharPoint]
    have hu' : j u₀ = u := Subtype.ext (unitaryLocalInclusion_torusLift c u hu₁)
    rwa [hu']
  have hu₀ : u₀.1 ∈ unitaryLevel c := by
    rw [mem_unitaryLevel, unitaryLocalInclusion_torusLift]
    exact hu
  change ξ (unitaryCocharHom c (Multiplicative.ofAdd m)) = ξ t
  rw [htu₀, map_mul, hξ u₀ hu₀, mul_one]

/-- The evaluation on the unitary cocharacter algebra defined by a torus character. -/
def unitaryCocharacterEvaluation (ξ : unitaryTorus c →* ℂˣ) : AddMonoidAlgebra ℂ Λ₀ →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ Λ₀ ((Units.coeHom ℂ).comp (ξ.comp (unitaryCocharHom c)))

theorem unitaryCocharacterEvaluation_single (ξ : unitaryTorus c →* ℂˣ) (m : Λ₀) (z : ℂ) :
    unitaryCocharacterEvaluation c ξ (AddMonoidAlgebra.single m z) =
      z * (ξ (unitaryCocharHom c (Multiplicative.ofAdd m)) : ℂ) :=
  AddMonoidAlgebra.lift_single _ _ _

/-- Evaluate the unitary chart Satake transform at the torus character. -/
def unitarySatakeCharacter (ξ : unitaryTorus c →* ℂˣ) :
    LevelHeckeAlgebra ℂ (unitaryLevel c) →ₐ[ℂ] ℂ :=
  (unitaryCocharacterEvaluation c ξ).comp ((unitaryChartValuation c hp).satake ℂ)

end Langlands.Shimura.CentralSimpleUnitaryData
