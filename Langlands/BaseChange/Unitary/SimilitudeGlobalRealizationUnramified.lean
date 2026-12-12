import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationCyclic
import Langlands.BaseChange.Unitary.SimilitudeGlobalDatum
import Langlands.Global.AdelicFunctoriality.CompletedRamification
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor

/-!
# An unramified field chart at an actual finite place
-/

noncomputable section

open NumberField Algebra Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Local Langlands.LocalField
open scoped NumberField TensorProduct WithZero
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.BaseChange.Unitary

variable {k P : Type} [Field k] [NumberField k] [Field P] [NumberField P] [Algebra k P]
  (v : Langlands.Global.FinitePlace k)

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

local notation "K" => FiniteCompletion k v
local notation "T" => K ⊗[k] P

private theorem uniquePlace_of_fieldChart {U : Type} [Field U] [Algebra K U]
    (f : T ≃ₐ[K] U) (w w' : FinitePlacesAbove P v) : w' = w := by
  classical
  by_contra hne
  let e := AlgEquiv.ofBijective (finiteTensorMap (L := P) v) ((completedTensorComparison k P).1 v)
  let g := e.symm.trans f
  let a : ∀ q : FinitePlacesAbove P v, FiniteCompletion P q.val := Pi.single w 1
  let b : ∀ q : FinitePlacesAbove P v, FiniteCompletion P q.val := Pi.single w' 1
  have ha : a ≠ 0 := by
    intro h
    have h' := congrFun h w
    simp [a] at h'
  have hb : b ≠ 0 := by
    intro h
    have h' := congrFun h w'
    simp [b] at h'
  have hab : a * b = 0 := by
    ext q
    by_cases h : q = w
    · subst q
      simp [a, b, Pi.single_eq_of_ne (Ne.symm (show w' ≠ w from hne))]
    · simp [a, b, Pi.single_eq_of_ne h]
  have h : g a * g b = 0 := by rw [← map_mul, hab, map_zero]
  exact (mul_eq_zero.mp h).elim
    (fun h => ha (g.injective (h.trans (map_zero g).symm)))
    (fun h => hb (g.injective (h.trans (map_zero g).symm)))

/-- Identification of a completed tensor algebra with the unramified field forces one
upper place, with ramification index one and the specified completed degree. -/
theorem isUnramifiedFieldAt_of_unramifiedFieldChart (d : ℕ) (hd : 0 < d)
    (f : T ≃ₐ[K] finiteUnramifiedFieldOfDegree K d hd) :
    IsUnramifiedFieldAt k P v d := by
  let w := placeAbove P v
  have hw := uniquePlace_of_fieldChart v f w
  let U := finiteUnramifiedFieldOfDegree K d hd
  let W := FiniteCompletion P w.val
  let e : W ≃ₐ[K] U := (uniquePlaceTensorEquiv w hw).symm.trans f
  let : NontriviallyNormedField U := Langlands.LocalField.FiniteExtension.normedField K U
  let : ValuativeRel U := Langlands.LocalField.FiniteExtension.valuativeRel K U
  let : IsNonarchimedeanLocalField U := Langlands.LocalField.FiniteExtension.isLocalField K U
  let : ContinuousSMul K U := ⟨by
    simp only [Algebra.smul_def]
    exact ((spectralFiniteExtension_algebraMap_continuous K U).comp continuous_fst).mul
      continuous_snd⟩
  let : IsModuleTopology K W := isModuleTopology_adicCompletion w
  let : IsModuleTopology K U := by
    let : NontriviallyNormedField K := Valued.toNontriviallyNormedField _ (WithZero (Multiplicative ℤ))
    exact isModuleTopologyOfFiniteDimensional
  have he : Continuous e.toRingEquiv := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he' : Continuous e.toRingEquiv.symm :=
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hval (x : K) :
      (Valued.v (algebraMap K W x) : ℤᵐ⁰) = (Valued.v x : ℤᵐ⁰) := by
    have hh := LocalField.normalizedMultiplicativeValuation_map e.toRingEquiv he he'
      (algebraMap K W x)
    change (unramifiedFieldLocalData K d hd).discreteValuation (e (algebraMap K W x)) =
      (LocalFieldData.ofInstances W).discreteValuation (algebraMap K W x) at hh
    rw [e.commutes, unramifiedFieldLocalData_map, finiteCompletion_discreteValuation,
      finiteCompletion_discreteValuation] at hh
    exact hh.symm
  have hr : w.val.asIdeal.ramificationIdx (𝓞 k) = 1 := by
    obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective k (WithZero.exp (-1 : ℤ))
    have hh := hval x
    change Valued.v (AdelicFunctoriality.FiniteExtension.completionMap v w.val x) =
      Valued.v x at hh
    rw [AdelicFunctoriality.FiniteExtension.valuation_completionMap, hx,
      ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hh
    omega
  have hsep : Ring.HasFiniteQuotients (𝓞 k) := .of_module_finite ℤ _
  exact ⟨w, hw, Ideal.ramificationIdx_eq_one_iff.mp hr,
    e.toLinearEquiv.finrank_eq.trans (finiteUnramifiedFieldOfDegree_finrank K d hd)⟩

end Langlands.BaseChange.Unitary
