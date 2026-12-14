import Langlands.Shimura.Unitary.HarrisClozelUnitarySatakeIntegral
import Langlands.Shimura.LevelHeckeAverage
import Langlands.Representation.Compact.AverageEigenSubquotient
import Langlands.LinearAlgebra.CommutativeAlgebraEigenvector
import Langlands.Shimura.Unitary.UnitarySphericalLine

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open NumberField Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData
open KottwitzUnramified KottwitzUnramified.Satake SatakeAlgebra LevelHecke
open Langlands.Compact.CharZero

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {p : Langlands.Global.FinitePlace ℚ} {n : ℕ}
  {A : Type} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A n} (c : UnramifiedChart D.toSecondKindInvolution p n)
  (hp : IsUnramifiedAt p K)

local notation "U" => PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (Sum.inr p)
local notation "J" => unitaryLevel c
local notation "Λ₀" => unitaryCocharacters E K p n
local notation "ν" => unitaryChartValuation c hp

/-- The diagonal valuation in the lattice of multiplier exponent zero. -/
def unitaryTorusVal (hp : IsUnramifiedAt p K) : unitaryTorus c →* Multiplicative Λ₀ where
  toFun t := Multiplicative.ofAdd (unitaryChartValuation c hp t.1)
  map_one' := congrArg Multiplicative.ofAdd (unitaryChartValuation c hp).map_one
  map_mul' t s := congrArg Multiplicative.ofAdd ((unitaryChartValuation c hp).map_mem_mul t.1 s.1
    (unitaryTorus_le_unitaryBorel c t.2))

theorem unitaryTorusVal_of_mem {t : unitaryTorus c} (ht : t.1 ∈ J) :
    unitaryTorusVal c hp t = 1 := by
  have h := (ν).map_mul_mem 1 t.1 ht
  rw [one_mul, (ν).map_one] at h
  exact congrArg Multiplicative.ofAdd h

theorem unitaryTorusVal_cochar (m : Multiplicative Λ₀) :
    unitaryTorusVal c hp (unitaryCocharHom c m) = m := by
  change Multiplicative.ofAdd (ν (unitaryCocharPoint c m.toAdd.1 m.toAdd.2).1) = m
  apply congrArg Multiplicative.ofAdd (a₂ := m.toAdd)
  apply Subtype.ext
  rw [unitaryChartValuation_coe, unitaryLocalInclusion_cocharPoint c m.toAdd.1 m.toAdd.2]
  exact chartValuation_cocharPoint c hp (Nat.zero_lt_of_lt D.rank_gt_one) m.toAdd.1

/-- Every complex character of the unitary level Hecke algebra is evaluation at an
unramified torus character. -/
theorem exists_unitarySatakeCharacter (ω : LevelHeckeAlgebra ℂ J →ₐ[ℂ] ℂ) :
    ∃ ξ : unitaryTorus c →* ℂˣ, IsUnitaryUnramifiedCharacter c ξ ∧
      unitarySatakeCharacter c hp ξ = ω := by
  obtain ⟨χ, hχ⟩ := exists_unitarySatake_extension c ω hp
  let χmon := (χ.toMonoidHom.comp (AddMonoidAlgebra.of ℂ Λ₀)).toHomUnits
  let ξ := χmon.comp (unitaryTorusVal c hp)
  refine ⟨ξ, ?_, ?_⟩
  · intro t ht
    change χmon (unitaryTorusVal c hp t) = 1
    rw [unitaryTorusVal_of_mem c hp ht, map_one]
  · have he (Q : AddMonoidAlgebra ℂ Λ₀) : unitaryCocharacterEvaluation c ξ Q = χ Q := by
      induction Q using AddMonoidAlgebra.induction_on with
      | of m =>
        change unitaryCocharacterEvaluation c ξ (AddMonoidAlgebra.single m 1) = _
        rw [unitaryCocharacterEvaluation_single, one_mul]
        unfold ξ
        rw [MonoidHom.comp_apply, unitaryTorusVal_cochar]
        rfl
      | add _ _ h h' => rw [map_add, map_add, h, h']
      | smul _ _ h => rw [map_smul, map_smul, h]
    exact AlgHom.ext fun a => (he ((ν).satake ℂ a)).trans (hχ a)

include hp in
/-- An irreducible admissible representation with nonzero unitary level vectors is
a subquotient of an unramified principal series. -/
theorem exists_unitaryPrincipalSeries {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ U V) (hirr : τ.IsIrreducible) (hadm : IsAdmissible τ)
    (hfix : fixedVectors τ J ≠ ⊥) :
    ∃ ξ : unitaryTorus c →* ℂˣ, IsUnitaryUnramifiedCharacter c ξ ∧
      IsSubquotientOf (unitaryPrincipalSeries c ξ).representation τ := by
  classical
  let L : CompactOpenLevel U := ⟨unitaryLevelOpenSubgroup c, unitaryLevel_isCompact c⟩
  have : Module.Finite ℂ (fixedVectors τ J) := hadm.2 L.openSubgroup
  have : Nontrivial (fixedVectors τ J) := Submodule.nontrivial_iff_ne_bot.mpr hfix
  obtain ⟨ω, v, hv, hω⟩ := LinearAlgebra.exists_algHom_eigenvector ℂ (LevelHeckeAlgebra ℂ J)
    (fixedVectors τ J) (fun a b => unitaryHecke_mul_comm c a b hp)
  obtain ⟨ξ, hξ, he⟩ := exists_unitarySatakeCharacter c hp ω
  refine ⟨ξ, hξ, ?_⟩
  let π := unitaryPrincipalSeries c ξ
  obtain ⟨⟨e⟩, hπ⟩ := unitarySphericalLine c hp ξ hξ
  let f := e.symm 1
  have hf : f ≠ 0 := (map_ne_zero_iff e.symm e.symm.injective).mpr one_ne_zero
  rw [he] at hπ
  let a : U → ℂ := fun g =>
    (@Fintype.card (HeckeCosets L L g) (fintype_heckeCosets L L g) : ℂ)⁻¹ * ω (doubleCoset L g)
  have h₁ (g : U) : averageMap π.representation π.isSmooth L.openSubgroup L.isCompact
      (π.representation g f.1) = a g • f.1 := by
    rw [averageMap_apply_eq_doubleCoset_smul π.representation π.isSmooth L g f,
      hπ (doubleCoset L g), Submodule.coe_smul, smul_smul]
  have h₂ (g : U) : averageMap τ hadm.1 L.openSubgroup L.isCompact (τ g v.1) = a g • v.1 := by
    rw [averageMap_apply_eq_doubleCoset_smul τ hadm.1 L g v,
      hω (doubleCoset L g), Submodule.coe_smul, smul_smul]
  exact exists_subquotient_of_average_eigen π.representation τ π.isSmooth hadm.1
    L.openSubgroup L.isCompact (f₀ := f.1) (fun h => hf (Subtype.ext h)) v.2
    (fun h => hv (Subtype.ext h)) a h₁ h₂

end Langlands.Shimura.CentralSimpleUnitaryData
