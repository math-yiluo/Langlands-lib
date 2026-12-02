import Langlands.Geometry.Building.TameDescent.BuildingDescent
import FontaineWintenberger.APF.BaseChange.EmbeddingComparison
import Langlands.GaloisCohomology.Local.Arithmetic.SeparableClosure
import Langlands.LocalFactor.Ramification.Wintenberger.FieldClass
import FontaineWintenberger.Ramification.Fields.Inertia
import FontaineWintenberger.Ramification.Upper.Transport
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

local instance baseNormedField : NontriviallyNormedField F := LocalGalois.localNormedField F

local instance basePerfectResidueLocalField : FontaineWintenberger.IsPerfectResidueLocalField F :=
  Ramification.Wintenberger.localField_isPerfectResidueLocalField F

local notation "v" => FontaineWintenberger.spectralValuation F L
local notation "B" => FontaineWintenberger.spectralIntegerRing F L
local notation "I" => FontaineWintenberger.lowerRamificationGroup (L ≃ₐ[F] L)
    (IsLocalRing.maximalIdeal B) 0

/-- The maximal unramified intermediate field of the finite Galois extension. -/
def tameDescentIntermediateField : IntermediateField F L := IntermediateField.fixedField I

local notation "U" => tameDescentIntermediateField F L
local notation "w" => Valuation.comap (algebraMap U L) v
local notation "A" => Valuation.valuationSubring w
local notation "O" => Valuation.valuationSubring (NormedField.valuation (K := F))

instance tameDescentIntermediateField_isGalois : IsGalois F U := by
  unfold tameDescentIntermediateField
  infer_instance

variable [ValuativeExtension F L]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [FiniteDimensional F L] in
private theorem spectral_le_iff (x y : L) : v x ≤ v y ↔ x ≤ᵥ y := by
  change spectralNorm F L x ≤ spectralNorm F L y ↔ x ≤ᵥ y
  exact (vle_iff_spectralNorm_le (K := F) x y).symm

private def baseIntegerEquiv : O ≃+* 𝒪[F] :=
  RingEquiv.subringCongr (LocalGalois.localNormedField_integer F)

private def topIntegerEquiv : B ≃+* 𝒪[L] :=
  RingEquiv.subringCongr (by
    ext x
    change v x ≤ 1 ↔ valuation L x ≤ 1
    rw [← map_one v, ← map_one (valuation L), spectral_le_iff F L,
      (valuation L).vle_iff_le])

private def intermediateIntegerEquiv : A ≃+* 𝒪[U] :=
  RingEquiv.subringCongr (by
    ext x
    change w x ≤ 1 ↔ valuation U x ≤ 1
    rw [← map_one w, ← map_one (valuation U), Valuation.comap_apply,
      Valuation.comap_apply, spectral_le_iff F L,
      ValuativeExtension.vle_iff_vle, (valuation U).vle_iff_le])

/-- The lower step of the inertia fixed-field tower has normalized index one. -/
theorem tameDescentIntermediateField_index : IsRamificationIndex F U 1 := by
  let : IsDiscreteValuationRing A :=
    FontaineWintenberger.intermediate_spectral_isDiscreteValuationRing F L U
  have h := FontaineWintenberger.local_ramificationIdx_ringEquiv (baseIntegerEquiv F)
    (intermediateIntegerEquiv F L) (fun _ => Subtype.ext rfl)
  have h := (FontaineWintenberger.inertia_fixedField_ramificationIdx F L).symm.trans h.symm
  rw [h]
  exact isRamificationIndex_integerRing F U

/-- The upper step of the inertia fixed-field tower has normalized index equal to its degree. -/
theorem tameDescentIntermediateField_topIndex :
    IsRamificationIndex U L (Module.finrank U L) := by
  let : IsDiscreteValuationRing A :=
    FontaineWintenberger.intermediate_spectral_isDiscreteValuationRing F L U
  have h := FontaineWintenberger.local_ramificationIdx_ringEquiv (intermediateIntegerEquiv F L)
    (topIntegerEquiv F L) (fun _ => Subtype.ext rfl)
  have hdegree : Module.finrank U L = (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[U] :=
    (FontaineWintenberger.inertia_fixedField_top_ramificationIdx_eq_field_finrank F L).symm.trans h.symm
  rw [hdegree]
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
