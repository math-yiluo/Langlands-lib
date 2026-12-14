import Langlands.Shimura.Unitary.KottwitzInertiaFixed
import Langlands.LocalField.SuppliedPadicExtension

/-! # Local field data for the field factors of chart algebras -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped WithZero

namespace Langlands.Shimura.KottwitzLocal
open KottwitzUnramified KottwitzDual

attribute [local instance] splitGeometricBaseAlgebra

variable {p : ℕ} [Fact p.Prime]

/-- The p-adic field underlying a finite extension of the chart base. -/
def chartFactorField (p : ℕ) [Fact p.Prime] (S : Type*) [Field S] [Algebra (BaseField p) S]
    [Module.Finite (BaseField p) S] : PadicField p := by
  let B := BaseField p
  let g : ℚ_[p] →+* B := (baseFieldEquiv p).symm.toRingEquiv.toRingHom
  let : Algebra ℚ_[p] B := g.toAlgebra
  let : Algebra ℚ_[p] S := ((algebraMap B S).comp g).toAlgebra
  let : IsScalarTower ℚ_[p] B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module.Finite ℚ_[p] B := Module.Finite.of_surjective (Algebra.linearMap ℚ_[p] B)
    (baseFieldEquiv p).symm.surjective
  let : Module.Finite ℚ_[p] S := Module.Finite.trans B S
  exact PadicField.ofField S

abbrev chartFactorData (p : ℕ) [Fact p.Prime] (S : Type*) [Field S] [Algebra (BaseField p) S]
    [Module.Finite (BaseField p) S] : LocalFieldData S :=
  (chartFactorField p S).canonicalTopologicalData.toLocalFieldData

variable (p) (S : Type*) [Field S] [Algebra (BaseField p) S] [Module.Finite (BaseField p) S]

theorem chartFactorData_continuous :
    letI := (chartFactorData p S).topology
    Continuous (algebraMap (BaseField p) S) := by
  let F := chartFactorField p S
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.moduleTopology
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  have h : Continuous (algebraMap ℚ_[p] F.Carrier) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap ℚ_[p] F.Carrier)
  have he : Continuous (baseFieldEquiv p) :=
    (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).symm.continuous
  have eq : algebraMap (BaseField p) S = (algebraMap ℚ_[p] F.Carrier).comp (baseFieldEquiv p).toRingEquiv.toRingHom := by
    ext x
    change _ = algebraMap (BaseField p) S ((baseFieldEquiv p).symm (baseFieldEquiv p x))
    rw [AlgEquiv.symm_apply_apply]
  rw [eq]
  exact h.comp he

theorem chartFactorData_module :
    letI := (chartFactorData p S).topology
    IsModuleTopology (BaseField p) S := by
  let := (chartFactorData p S).topology
  let := (chartFactorData p S).valuativeRel
  let := (chartFactorData p S).localField
  let : ContinuousSMul (BaseField p) S := by
    apply continuousSMul_of_algebraMap
    exact chartFactorData_continuous p S
  let : NontriviallyNormedField (BaseField p) :=
    Langlands.Global.AdelicSpaceLocalFields.normedField (𝓞 ℚ) ℚ (rationalPrimePlace p)
  let := IsTopologicalAddGroup.rightUniformSpace S
  let := isUniformAddGroup_of_addCommGroup (G := S)
  let := HarmonicAnalysis.GeneralLocalField.t2Space S
  exact isModuleTopologyOfFiniteDimensional

variable {p S}

theorem InertiaFixed.chartFactor_ramification (hS : InertiaFixed p S) :
    (chartFactorField p S).canonicalTopologicalData.ramificationIndex = 1 := by
  let F := chartFactorField p S
  let e : S →ₐ[BaseField p] PadicAlgCl p := IsAlgClosed.lift
  let f : F.Carrier →ₐ[ℚ_[p]] PadicAlgCl p :=
    { toRingHom := e.toRingHom
      commutes' := fun a => by
        refine (e.commutes ((baseFieldEquiv p).symm a)).trans ?_
        change algebraMap ℚ_[p] (PadicAlgCl p) (baseFieldEquiv p ((baseFieldEquiv p).symm a)) = _
        rw [AlgEquiv.apply_symm_apply] }
  exact InertiaFixed.ramification_eq_one F f (hS e)

theorem InertiaFixed.valuation_prime (hS : InertiaFixed p S) :
    (chartFactorData p S).discreteValuation (p : S) = WithZero.exp (-1) := by
  let F := chartFactorField p S
  let T := F.canonicalTopologicalData
  have hp := T.ramificationIndex_cast
  rw [hS.chartFactor_ramification, Nat.cast_one, PadicField.TopologicalData.ord] at hp
  have hx : (p : F.Carrier) ≠ 0 := by
    have : CharZero F.Carrier := Algebra.charZero_of_charZero ℚ_[p] _
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [show (-1 : ℤ) = WithZero.log (T.discreteValuation (p : F.Carrier)) from by rw [hp, neg_neg],
    WithZero.exp_log (T.discreteValuation.ne_zero_iff.mpr hx)]
  rfl

section Valuations

variable {k L : Type*} [Field k] [Field L] [TopologicalSpace k] [ValuativeRel k]
    [IsNonarchimedeanLocalField k] [TopologicalSpace L] [ValuativeRel L] [IsNonarchimedeanLocalField L]

/-- A continuous embedding preserves normalized valuation when a uniformizer upstairs
lies in its image. -/
theorem valuation_map_of_uniformizer (f : k →+* L) (hf : Continuous f) (a : k)
    (ha : (LocalFieldData.ofInstances L).discreteValuation (f a) = WithZero.exp (-1)) (x : k) :
    (LocalFieldData.ofInstances L).discreteValuation (f x) =
      (LocalFieldData.ofInstances k).discreteValuation x := by
  let v := (LocalFieldData.ofInstances L).discreteValuation
  let w := (LocalFieldData.ofInstances k).discreteValuation
  have h1 : (v.comap f).IsEquiv w := by
    apply Valuation.isEquiv_iff_val_le_one.mpr
    intro y
    change v (f y) ≤ 1 ↔ w y ≤ 1
    let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt L
    let d := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt k
    change e (ValuativeRel.valuation L (f y)) ≤ 1 ↔ d (ValuativeRel.valuation k y) ≤ 1
    conv_lhs => rw [← map_one e, OrderIsoClass.map_le_map_iff e]
    conv_rhs => rw [← map_one d, OrderIsoClass.map_le_map_iff d]
    exact LocalField.mem_integers_map_iff_of_continuous f hf y
  have h2 : Function.Surjective (v.comap f) := by
    intro z
    by_cases hz : z = 0
    · exact ⟨0, by rw [map_zero, hz]⟩
    refine ⟨a ^ (-WithZero.log z), ?_⟩
    change (LocalFieldData.ofInstances L).discreteValuation (f _) = _
    rw [map_zpow₀, map_zpow₀, ha, ← WithZero.exp_zsmul, smul_eq_mul, neg_mul_neg, mul_one,
      WithZero.exp_log hz]
  exact DFunLike.congr_fun (LocalField.valuation_eq_of_isEquiv_of_surjective h1 h2
    (LocalFieldData.ofInstances k).discreteValuation_surjective) x

end Valuations
end Langlands.Shimura.KottwitzLocal
