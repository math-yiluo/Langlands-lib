import Langlands.Geometry.Building.TameDescent.MaximalUnramifiedOrder
import Langlands.BruhatTits.IntegralModels.UnramifiedTorusIwahoriModelAssembly
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! # Finite free extensions of maximal unramified integer rings -/

noncomputable section

universe u

open scoped ValuativeRel
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Geometry.Building.MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L]
  (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)

local instance : NontriviallyNormedField F := localNormedField F
local instance : IsUltrametricDist F := localNormedField_ultrametric F
local instance : CompleteSpace F := localNormedField_complete F

local notation "B" => baseIntegers F
local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L
local notation "O" => fixedFieldIntegers F
local notation "O'" => fixedFieldIntegers L
local notation "Ω" => SeparableClosure F
local notation "Ω'" => SeparableClosure L
local notation "i" => inertiaFixedFieldMap F L j

/-- The upper integer ring is the integral closure of the lower integer ring
in the upper maximal unramified field. -/
theorem inertiaFixedFieldIntegerMap_isIntegralClosure :
    letI : Algebra O K' := ((i).comp (O).subtype).toAlgebra
    IsIntegralClosure O' O K' := by
  let : Algebra O K' := ((i).comp (O).subtype).toAlgebra
  let bK : B →+* K := (algebraMap F K).comp (algebraMap B F)
  let bO : B →+* O := (integerToFixedField F).comp
    (RingEquiv.subringCongr (localNormedField_integer F)).toRingHom
  let : Algebra B O := bO.toAlgebra
  let : Algebra B K := bK.toAlgebra
  let : Algebra B K' := ((i).comp bK).toAlgebra
  let : IsScalarTower B O K := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower B O K' := IsScalarTower.of_algebraMap_eq' rfl
  have hK : ∀ a : K, IsIntegral B a ↔ a ∈ O := by
    intro a
    rw [fixedFieldIntegers_eq]
    exact integral_iff_mem_spectralIntegers F K a
  let : Algebra.IsIntegral B O := ⟨fun a => by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom B O K)
      (IsFractionRing.injective O K)).mp
    exact (hK a).mpr a.property⟩
  have hcompat : (algebraMap K' Ω').comp (algebraMap B K') =
      j.toRingHom.comp (algebraMap B Ω) := by
    apply RingHom.ext
    intro a
    change j (algebraMap F Ω (a : F)) = j (algebraMap B Ω a)
    rfl
  have hK' (a : K') : IsIntegral B a ↔ a ∈ O' := by
    let a₀ := j.symm (algebraMap K' Ω' a)
    have ha : j a₀ = algebraMap K' Ω' a := j.apply_symm_apply _
    have h₀ : IsIntegral B a ↔ IsIntegral B a₀ := by
      change (algebraMap B K').IsIntegralElem a ↔ (algebraMap B Ω).IsIntegralElem a₀
      rw [← RingHom.IsIntegralElem.map_iff (g := algebraMap K' Ω')
        (algebraMap K' Ω').injective, ← RingHom.IsIntegralElem.map_iff (g := j.toRingHom)
        j.injective, hcompat]
      exact iff_of_eq (congrArg (fun z => (j.toRingEquiv.toRingHom.comp
        (algebraMap B Ω)).IsIntegralElem z) ha.symm)
    rw [h₀, integral_iff_mem_spectralIntegers F Ω a₀, ← sepClosureIntegers_eq]
    change sepClosureValuation F a₀ ≤ 1 ↔ sepClosureValuation L (algebraMap K' Ω' a) ≤ 1
    simpa only [ha, map_one] using (sepClosureValuation_le_iff F L j a₀ 1).symm
  refine ⟨IsFractionRing.injective O' K', fun {a} => ?_⟩
  constructor
  · intro ha
    exact ⟨⟨a, (hK' a).mp (isIntegral_trans a ha)⟩, rfl⟩
  · rintro ⟨o, rfl⟩
    exact ((hK' o).mpr o.property).tower_top

/-- A finite separable extension of the maximal unramified fields gives a
finite free extension of their integer rings through the induced map. -/
theorem inertiaFixedFieldIntegerMap_finite_free
    (hfin : letI : Algebra K K' := (i).toAlgebra; FiniteDimensional K K')
    (hsep : letI : Algebra K K' := (i).toAlgebra; Algebra.IsSeparable K K') :
    letI : Algebra O O' := (inertiaFixedFieldIntegerMap F L j).toAlgebra
    Module.Finite O O' ∧ Module.Free O O' := by
  let : Algebra O O' := (inertiaFixedFieldIntegerMap F L j).toAlgebra
  let : Algebra K K' := (i).toAlgebra
  let : Algebra O K' := ((i).comp (O).subtype).toAlgebra
  let : IsScalarTower O K K' := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower O O' K' := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional K K' := hfin
  let : Algebra.IsSeparable K K' := hsep
  let : IsDiscreteValuationRing O := fixedFieldIntegersIsDVR_of_valuesFromBase F
    (fixedFieldValuesFromBase F)
  let : IsIntegralClosure O' O K' := inertiaFixedFieldIntegerMap_isIntegralClosure F L j
  let : Module.IsTorsionFree O K' := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((i).injective.comp (IsFractionRing.injective O K))
  exact ⟨IsIntegralClosure.finite O K K' O', IsIntegralClosure.module_free O K K' O'⟩

/-- For a finite valued intermediate extension `L/F` and an identification of
separable closures over `L`, if the induced extension of maximal unramified
fields is finite separable, then the induced map of their integer rings makes
the upper ring a finite free module over the lower ring. -/
def MaximalUnramifiedIntegersStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension F L] (j : SeparableClosure F ≃ₐ[L] SeparableClosure L),
    (letI : Algebra (inertiaFixedField F) (inertiaFixedField L) :=
      (inertiaFixedFieldMap F L j).toAlgebra
     FiniteDimensional (inertiaFixedField F) (inertiaFixedField L)) →
    (letI : Algebra (inertiaFixedField F) (inertiaFixedField L) :=
      (inertiaFixedFieldMap F L j).toAlgebra
     Algebra.IsSeparable (inertiaFixedField F) (inertiaFixedField L)) →
    letI : Algebra (fixedFieldIntegers F) (fixedFieldIntegers L) :=
      (inertiaFixedFieldIntegerMap F L j).toAlgebra
    Module.Finite (fixedFieldIntegers F) (fixedFieldIntegers L) ∧
      Module.Free (fixedFieldIntegers F) (fixedFieldIntegers L)

theorem maximalUnramifiedIntegers : MaximalUnramifiedIntegersStatement.{u} := by
  intro F _ _ _ _ L _ _ _ _ _ j hfin hsep
  exact inertiaFixedFieldIntegerMap_finite_free F L j hfin hsep

end Langlands.Geometry.Building.MaximalUnramified
