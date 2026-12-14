import Langlands.LocalField.SuppliedPadicExtension
import Langlands.ClassFieldTheory.Local.UnramifiedIntegerAlgebraProof
import Langlands.ClassFieldTheory.Local.UnramifiedIntegerGenericFibre
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Local field maps preserving the normalized valuation -/

set_option autoImplicit false
noncomputable section

open ValuativeRel Topology
open scoped TensorProduct
universe u v w

namespace Langlands.LocalField

open ClassFieldTheory.Local LocalGalois

/-- A field map preserving the two normalized valuations. -/
structure UnramifiedMap (K : Type u) (L : Type v)
    [Field K] [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [Field L] [TopologicalSpace L] [ValuativeRel L] [IsNonarchimedeanLocalField L] where
  hom : K →+* L
  valuation_eq : ∀ x, discreteLocalValuation L (hom x) = discreteLocalValuation K x

namespace UnramifiedMap

variable {K : Type u} {L : Type v}
  [Field K] [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [Field L] [TopologicalSpace L] [ValuativeRel L] [IsNonarchimedeanLocalField L]
  (f : UnramifiedMap K L)

def comp {J : Type w} [Field J] [TopologicalSpace J] [ValuativeRel J]
    [IsNonarchimedeanLocalField J] (g : UnramifiedMap J K) : UnramifiedMap J L where
  hom := f.hom.comp g.hom
  valuation_eq x := (f.valuation_eq (g.hom x)).trans (g.valuation_eq x)

theorem continuous : Continuous f.hom := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine ((IsValuativeTopology.hasBasis_nhds' x).tendsto_iff
    (IsValuativeTopology.hasBasis_nhds' (f.hom x))).mpr ?_
  intro r hr
  obtain ⟨y,rfl⟩ := valuation_surjective r
  obtain ⟨z,hz⟩ := discreteLocalValuation_surjective K (discreteLocalValuation L y)
  have hn : valuation K z ≠ 0 := by
    intro h
    rw [(Valuation.zero_iff _).mp h, map_zero] at hz
    exact hr (by rw [(Valuation.zero_iff _).mp hz.symm, map_zero])
  refine ⟨valuation K z, hn, fun t ht => ?_⟩
  change valuation L (f.hom t - f.hom x) < valuation L y
  rw [← map_sub, ← (valuation L).vlt_iff_lt, (discreteLocalValuation L).vlt_iff_lt,
    f.valuation_eq, ← hz, ← (discreteLocalValuation K).vlt_iff_lt, (valuation K).vlt_iff_lt]
  exact ht

theorem finite : letI := f.hom.toAlgebra; FiniteDimensional K L := by
  let _ := f.hom.toAlgebra
  let _ := localNormedField K
  let _ := localNormedField_complete K
  let _ := localNormedField L
  let _ : ContinuousSMul K L := continuousSMul_of_algebraMap K L f.continuous
  exact FiniteDimensional.of_locallyCompactSpace K

/-- The homomorphism of integer rings. -/
def integerMap : 𝒪[K] →+* 𝒪[L] :=
  letI := f.hom.toAlgebra
  letI : ValuativeExtension K L := valuativeExtension_of_continuous f.continuous
  algebraMap 𝒪[K] 𝒪[L]

@[simp] theorem integerMap_coe (x : 𝒪[K]) : (f.integerMap x : L) = f.hom x := rfl

theorem integer_properties : letI := f.integerMap.toAlgebra
    Module.Finite 𝒪[K] 𝒪[L] ∧ Module.Free 𝒪[K] 𝒪[L] ∧ Algebra.Etale 𝒪[K] 𝒪[L] := by
  let _ := f.hom.toAlgebra
  let _ : ValuativeExtension K L := valuativeExtension_of_continuous f.continuous
  let _ : FiniteDimensional K L := f.finite
  exact unramifiedIntegerAlgebra K L f.continuous
    (localRamificationFactor_eq_one_of_discreteLocalValuation K L f.valuation_eq)

/-- Scalar extension in the order used by Weil restriction points. -/
def genericEquiv : letI := f.integerMap.toAlgebra
    𝒪[L] ⊗[𝒪[K]] K ≃+* L := by
  let _ := f.hom.toAlgebra
  let _ : ValuativeExtension K L := valuativeExtension_of_continuous f.continuous
  exact (Algebra.TensorProduct.comm 𝒪[K] 𝒪[L] K).toRingEquiv.trans
    (unramifiedIntegerGenericEquiv K L
      (localRamificationFactor_eq_one_of_discreteLocalValuation K L f.valuation_eq)).toRingEquiv

@[simp] theorem genericEquiv_tmul (x : 𝒪[L]) (y : K) : letI := f.integerMap.toAlgebra
    f.genericEquiv (x ⊗ₜ[𝒪[K]] y) = f.hom y * (x : L) := by
  let _ := f.hom.toAlgebra
  let _ : ValuativeExtension K L := valuativeExtension_of_continuous f.continuous
  exact unramifiedIntegerGenericEquiv_tmul K L
    (localRamificationFactor_eq_one_of_discreteLocalValuation K L f.valuation_eq) y x

end UnramifiedMap
end Langlands.LocalField
