import Langlands.Geometry.Building.TameDescent.BuildingDescent
import Langlands.LocalFactor.Ramification.Wintenberger.InertiaField
import Langlands.GaloisCohomology.Local.Arithmetic.SeparableClosure
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.SeparableNormValuation

/-! # The ramification tower for tame building descent -/

noncomputable section

universe u

open scoped ValuativeRel
open ValuativeRel
open Langlands.GaloisCohomology.Local
open scoped Langlands.GaloisCohomology.Local.IntermediateFieldStructure

namespace Langlands.Geometry.Building

section NormalizedOrder

variable (F L : Type u)
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]

/-- The order on building apartments scales by the DVR ramification index. -/
theorem isRamificationIndex_integerRing :
    IsRamificationIndex F L ((𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[F]) := by
  let : IsIntegralClosure 𝒪[L] 𝒪[F] L :=
    LocalFieldTheory.localCompleteDVF_integerRing_isIntegralClosure F L
  intro t
  let e := (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[F]
  let tL := Units.map (algebraMap F L).toMonoidHom t
  have h := LocalClassFieldTheory.v_mapBaseUnitsToExtensionUnits_eq_ramificationIdx_mul F L t
  change LocalFieldTheory.IsNonarchimedeanLocalField.v L (Additive.ofMul tL) =
    (e : ℤ) * LocalFieldTheory.IsNonarchimedeanLocalField.v F (Additive.ofMul t) at h
  have hneg := congrArg (fun n : ℤ => -n) h
  rw [← mul_neg] at hneg
  change (Plancherel.fieldOrderUnits L tL).toAdd =
    (e : ℤ) * (Plancherel.fieldOrderUnits F t).toAdd at hneg
  change (((Plancherel.fieldOrderUnits L tL).toAdd : ℤ) : ℝ) =
    (e : ℝ) * ((Plancherel.fieldOrderUnits F t).toAdd : ℝ)
  exact_mod_cast hneg

omit [ValuativeExtension F L] [FiniteDimensional F L] [Algebra.IsSeparable F L] in
/-- A comparison on all units determines the numerical ramification index. -/
theorem IsRamificationIndex.eq {a b : ℕ}
    (ha : IsRamificationIndex F L a) (hb : IsRamificationIndex F L b) : a = b := by
  obtain ⟨t, ht⟩ := Plancherel.fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  have horder : localFieldOrder F t = 1 := by simp [localFieldOrder, ht]
  have h := (ha t).symm.trans (hb t)
  rw [horder, mul_one, mul_one] at h
  exact_mod_cast h

end NormalizedOrder

section InertiaField

variable (F L : Type u)
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

/-- The maximal unramified intermediate field of the finite Galois extension. -/
def tameDescentIntermediateField : IntermediateField F L :=
  Ramification.Wintenberger.inertiaField F L

local notation "U" => tameDescentIntermediateField F L

instance tameDescentIntermediateField_isGalois : IsGalois F U :=
  Ramification.Wintenberger.inertiaField_isGalois F L

variable [ValuativeExtension F L]

/-- The lower step of the inertia fixed-field tower has normalized index one. -/
theorem tameDescentIntermediateField_index : IsRamificationIndex F U 1 := by
  rw [← Ramification.Wintenberger.inertiaField_index F L]
  exact isRamificationIndex_integerRing F U

/-- The upper step of the inertia fixed-field tower has normalized index equal to its degree. -/
theorem tameDescentIntermediateField_topIndex :
    IsRamificationIndex U L (Module.finrank U L) := by
  have h : (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[U] = Module.finrank U L :=
    Ramification.Wintenberger.inertiaField_topIndex F L
  rw [← h]
  exact isRamificationIndex_integerRing U L

/-- The upper degree is the normalized index of the entire extension. -/
theorem tameDescentIntermediateField_degree {e : ℕ} (he : IsRamificationIndex F L e) :
    Module.finrank U L = e := by
  apply IsRamificationIndex.eq F L _ he
  intro t
  let tK := Units.map (algebraMap F U).toMonoidHom t
  have ht : Units.map (algebraMap U L).toMonoidHom tK =
      Units.map (algebraMap F L).toMonoidHom t := by
    apply Units.ext
    exact (IsScalarTower.algebraMap_apply F U L (t : F)).symm
  rw [← ht, tameDescentIntermediateField_topIndex F L tK,
    tameDescentIntermediateField_index F L t, Nat.cast_one, one_mul]

/-- The residue field of the lower step has the same characteristic as the base residue field. -/
theorem tameDescentIntermediateField_residueChar : ringChar 𝓀[U] = ringChar 𝓀[F] :=
  (Algebra.ringChar_eq 𝓀[F] 𝓀[U]).symm

end InertiaField

end Langlands.Geometry.Building
