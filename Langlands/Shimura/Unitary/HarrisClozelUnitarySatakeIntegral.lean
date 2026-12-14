import Langlands.Shimura.Unitary.HarrisClozelUnitaryCartan
import Langlands.Shimura.Unitary.UnitarySatakeImage
import Langlands.Shimura.Satake.IntegralCharacterExtension
import Mathlib.RingTheory.Invariant.Basic

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

open NumberField
open scoped CategoryTheory.MonObj
namespace Langlands.Shimura.CentralSimpleUnitaryData
open KottwitzUnramified KottwitzUnramified.Satake SatakeAlgebra LevelHecke

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {p : Langlands.Global.FinitePlace ℚ} {n : ℕ}

local notation "Λ" => localCocharacters E K p n
local notation "Λ₀" => unitaryCocharacters E K p n
local notation "W" => localWeylGroup E K p n
local notation "R" => AddMonoidAlgebra ℂ Λ₀

/-- The local Weyl action preserves the zero multiplier exponent. -/
def unitaryWeylAct (s : W) (m : Λ₀) : Λ₀ := ⟨weylAct s m.1, m.2⟩

omit [NumberField E] in
private theorem factor_add (s : W) (m l : Λ) :
    chartWeylFactor s (m + l) = chartWeylFactor s m * chartWeylFactor s l := by
  rw [chartWeylFactor, chartWeylFactor, chartWeylFactor, ← zpow_add]
  congr 1
  simp only [weylExponent, show (m + l).1.1 = m.1.1 + l.1.1 from rfl, Pi.add_apply,
    mul_add, Finset.sum_add_distrib]

/-- The Weyl action with the character twist of the unnormalized Satake transform. -/
def unitaryWeylMap (s : W) : R →ₐ[ℂ] R :=
  AddMonoidAlgebra.lift ℂ R Λ₀
    { toFun := fun m => AddMonoidAlgebra.single (unitaryWeylAct s m.toAdd)
        (chartWeylFactor s m.toAdd.1 : ℂ)
      map_one' := by
        have h : unitaryWeylAct s (0 : Λ₀) = 0 := Subtype.ext (Subtype.ext rfl)
        simp [h, chartWeylFactor, weylExponent, AddMonoidAlgebra.one_def]
      map_mul' := fun m l => by
        have h : unitaryWeylAct s (m * l).toAdd = unitaryWeylAct s m.toAdd + unitaryWeylAct s l.toAdd :=
          Subtype.ext (Subtype.ext rfl)
        simp only [h, AddMonoidAlgebra.single_mul_single, ← Units.val_mul]
        rw [show (m * l).toAdd.1 = m.toAdd.1 + l.toAdd.1 from rfl, factor_add] }

omit [NumberField E] in
theorem unitaryWeylMap_single (s : W) (m : Λ₀) (z : ℂ) :
    unitaryWeylMap s (AddMonoidAlgebra.single m z) =
      AddMonoidAlgebra.single (unitaryWeylAct s m) ((chartWeylFactor s m.1 : ℂ) * z) := by
  simp [unitaryWeylMap, mul_comm]

private theorem weyl_injective (s : W) : Function.Injective (weylAct s) := by
  intro m l h
  have h' := congrArg (weylAct s⁻¹) h
  simpa only [← weylAct_mul, inv_mul_cancel, weylAct_one] using h'

omit [NumberField E] in
private theorem incl_single (m : Λ₀) (z : ℂ) :
    unitaryCocharacterAlgebraInclusion (AddMonoidAlgebra.single m z) =
      AddMonoidAlgebra.single m.1 z := by
  change AddMonoidAlgebra.mapDomain (unitaryCocharacters E K p n).subtype _ = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

/-- Coefficients in the full chart lattice, including those outside the unitary lattice. -/
theorem unitaryWeylMap_coeff (s : W) (Q : R) (l : Λ) :
    (unitaryCocharacterAlgebraInclusion (unitaryWeylMap s Q)).coeff (weylAct s l) =
      (chartWeylFactor s l : ℂ) * (unitaryCocharacterAlgebraInclusion Q).coeff l := by
  classical
  induction Q using AddMonoidAlgebra.induction_on with
  | of m =>
    change (unitaryCocharacterAlgebraInclusion (unitaryWeylMap s (AddMonoidAlgebra.single m 1))).coeff
      (weylAct s l) = _ * (unitaryCocharacterAlgebraInclusion (AddMonoidAlgebra.single m 1)).coeff l
    rw [unitaryWeylMap_single, incl_single, incl_single]
    by_cases h : m.1 = l
    · subst l
      simp [unitaryWeylAct]
    · have hs : weylAct s m.1 ≠ weylAct s l := fun he => h (weyl_injective s he)
      simp [unitaryWeylAct, h, hs]
  | add Q Q' hQ hQ' => simp [AddMonoidAlgebra.coeff_add, hQ, hQ', mul_add]
  | smul z Q hQ => simp [AddMonoidAlgebra.coeff_smul, hQ, mul_left_comm]

/-- The twisted maps form a finite group action on the unitary group algebra. -/
@[instance_reducible] def unitaryWeylAction : MulSemiringAction W R where
  smul s Q := unitaryWeylMap s Q
  smul_zero s := map_zero (unitaryWeylMap s)
  smul_add s := map_add (unitaryWeylMap s)
  smul_one s := map_one (unitaryWeylMap s)
  smul_mul s := map_mul (unitaryWeylMap s)
  one_smul Q := by
    change unitaryWeylMap 1 Q = Q
    induction Q using AddMonoidAlgebra.induction_on with
    | of m =>
      have h : unitaryWeylAct 1 m = m := Subtype.ext (weylAct_one _)
      change unitaryWeylMap 1 (AddMonoidAlgebra.single m 1) = AddMonoidAlgebra.single m 1
      rw [unitaryWeylMap_single, h, chartWeylFactor, weylExponent_one, zpow_zero, Units.val_one, one_mul]
    | add _ _ h h' => rw [map_add, h, h']
    | smul _ _ h => rw [map_smul, h]
  mul_smul s t Q := by
    change unitaryWeylMap (s * t) Q = unitaryWeylMap s (unitaryWeylMap t Q)
    induction Q using AddMonoidAlgebra.induction_on with
    | of m =>
      have h : unitaryWeylAct (s * t) m = unitaryWeylAct s (unitaryWeylAct t m) :=
        Subtype.ext (weylAct_mul _ _ _)
      change unitaryWeylMap (s * t) (AddMonoidAlgebra.single m 1) =
        unitaryWeylMap s (unitaryWeylMap t (AddMonoidAlgebra.single m 1))
      rw [unitaryWeylMap_single, unitaryWeylMap_single, unitaryWeylMap_single, h]
      simp only [chartWeylFactor, weylExponent_mul, zpow_add, Units.val_mul, unitaryWeylAct, mul_one]
    | add _ _ h h' => rw [map_add, map_add, map_add, h, h']
    | smul _ _ h => rw [map_smul, map_smul, map_smul, h]

variable {A : Type} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A n} (c : UnramifiedChart D.toSecondKindInvolution p n)
  (hp : IsUnramifiedAt p K)

/-- Integrality over the unitary Satake image by the orbit polynomial. -/
theorem unitarySatake_integral :
    Algebra.IsIntegral ((unitaryChartValuation c hp).satake ℂ).range R := by
  let S := (unitaryChartValuation c hp).satake ℂ
  let : MulSemiringAction W R := unitaryWeylAction
  have : Algebra.IsInvariant S.range R W := by
    constructor
    intro Q hQ
    have he : HasTwistedCoefficients weylAct chartWeylFactor (unitaryCocharacterAlgebraInclusion Q) := by
      intro s l
      have hs : unitaryWeylMap s Q = Q := hQ s
      simpa only [hs] using unitaryWeylMap_coeff s Q l
    obtain ⟨a, ha⟩ := unitarySatakeImage c hp Q he
    exact ⟨⟨Q, a, ha⟩, rfl⟩
  exact Algebra.IsInvariant.isIntegral S.range R W

/-- Every complex character of the unitary Hecke algebra extends along Satake. -/
theorem exists_unitarySatake_extension (ω : LevelHeckeAlgebra ℂ (unitaryLevel c) →ₐ[ℂ] ℂ)
    (hunr : IsUnramifiedAt p K) :
    ∃ χ : R →ₐ[ℂ] ℂ, ∀ a, χ ((unitaryChartValuation c hunr).satake ℂ a) = ω a := by
  let S := (unitaryChartValuation c hunr).satake ℂ
  have : Algebra.IsIntegral S.range R := unitarySatake_integral c hunr
  let e := AlgEquiv.ofInjective S (unitarySatake_injective c hunr)
  obtain ⟨χ, hχ⟩ := exists_algHom_extend S.range (ω.comp e.symm.toAlgHom)
  refine ⟨χ, fun a => ?_⟩
  have h := hχ (e a)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at h
  exact h

end Langlands.Shimura.CentralSimpleUnitaryData
