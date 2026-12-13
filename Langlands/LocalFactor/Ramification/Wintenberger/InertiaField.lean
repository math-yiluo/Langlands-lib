import FontaineWintenberger.APF.BaseChange.EmbeddingComparison
import Langlands.GaloisCohomology.Local.Arithmetic.SeparableClosure
import Langlands.LocalFactor.Ramification.Wintenberger.FieldClass
import FontaineWintenberger.Ramification.Fields.Inertia
import FontaineWintenberger.Ramification.Upper.Transport

/-! # The inertia field and its two ramification indices -/

noncomputable section

universe u

open scoped ValuativeRel
open ValuativeRel
open Langlands.GaloisCohomology.Local
open scoped Langlands.GaloisCohomology.Local.IntermediateFieldStructure

namespace Langlands.Geometry.Building

variable (F : Type u)
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local instance baseNormedField : NontriviallyNormedField F := LocalGalois.localNormedField F

local instance basePerfectResidueLocalField : FontaineWintenberger.IsPerfectResidueLocalField F :=
  Ramification.Wintenberger.localField_isPerfectResidueLocalField F

end Langlands.Geometry.Building

namespace Langlands.Ramification.Wintenberger

section InertiaField

variable (F L : Type u)
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

attribute [local instance] Langlands.Geometry.Building.baseNormedField
  Langlands.Geometry.Building.basePerfectResidueLocalField

local notation "v" => FontaineWintenberger.spectralValuation F L
local notation "B" => FontaineWintenberger.spectralIntegerRing F L
local notation "I" => FontaineWintenberger.lowerRamificationGroup (L ≃ₐ[F] L)
    (IsLocalRing.maximalIdeal B) 0

/-- The maximal unramified intermediate field of the finite Galois extension. -/
def inertiaField : IntermediateField F L := IntermediateField.fixedField I

local notation "U" => inertiaField F L
local notation "w" => Valuation.comap (algebraMap U L) v
local notation "A" => Valuation.valuationSubring w
local notation "O" => Valuation.valuationSubring (NormedField.valuation (K := F))

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [FiniteDimensional F L] in
theorem inertiaField_isGalois : IsGalois F U := by
  unfold inertiaField
  infer_instance

attribute [local instance] inertiaField_isGalois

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

/-- The lower step of the inertia fixed-field tower has ramification index one. -/
theorem inertiaField_index : (𝓂[U] : Ideal 𝒪[U]).ramificationIdx 𝒪[F] = 1 := by
  let : IsDiscreteValuationRing A :=
    FontaineWintenberger.intermediate_spectral_isDiscreteValuationRing F L U
  have h := FontaineWintenberger.local_ramificationIdx_ringEquiv (baseIntegerEquiv F)
    (intermediateIntegerEquiv F L) (fun _ => Subtype.ext rfl)
  have h := (FontaineWintenberger.inertia_fixedField_ramificationIdx F L).symm.trans h.symm
  exact h.symm

/-- The upper step of the inertia fixed-field tower has ramification index equal to its degree. -/
theorem inertiaField_topIndex :
    (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[U] = Module.finrank U L := by
  let : IsDiscreteValuationRing A :=
    FontaineWintenberger.intermediate_spectral_isDiscreteValuationRing F L U
  have h := FontaineWintenberger.local_ramificationIdx_ringEquiv (intermediateIntegerEquiv F L)
    (topIntegerEquiv F L) (fun _ => Subtype.ext rfl)
  have hdegree : Module.finrank U L = (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[U] :=
    (FontaineWintenberger.inertia_fixedField_top_ramificationIdx_eq_field_finrank F L).symm.trans h.symm
  exact hdegree.symm

end InertiaField

end Langlands.Ramification.Wintenberger
