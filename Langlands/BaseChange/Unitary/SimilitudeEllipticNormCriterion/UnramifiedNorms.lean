import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterion.TensorMatrix
import Langlands.BaseChange.Unitary.SimilitudeEtaleTopology
import Langlands.BaseChange.Unitary.SimilitudeFieldCoefficients
import Langlands.BaseChange.Unitary.SimilitudeScalarValuation
import Langlands.BaseChange.Unitary.UnramifiedQuadraticNorm
import Langlands.BaseChange.CyclicNormDeterminant

/-! # Local norms for unramified similitude coordinates -/

noncomputable section

set_option autoImplicit false

open Additive Langlands.ClassFieldTheory.Local Langlands.LocalClassField
open scoped WithZero

namespace Langlands.BaseChange.Unitary

namespace UnramifiedEtaleCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedEtaleCoordinates F)

theorem discreteLocalValuation_map (i : E.I) (x : F) :
    discreteLocalValuation (E.B i) (algebraMap F (E.B i) x) = discreteLocalValuation F x :=
  E.unramified i x

theorem componentValuativeExtension (i : E.I) : ValuativeExtension F (E.B i) :=
  ⟨fun x y => by
    rw [Valuation.Compatible.vle_iff_le (v := discreteLocalValuation (E.B i)),
      Valuation.Compatible.vle_iff_le (v := discreteLocalValuation F),
      E.discreteLocalValuation_map, E.discreteLocalValuation_map]⟩

theorem componentRamificationFactor (i : E.I) : localRamificationFactor F (E.B i) = 1 := by
  have h : normalizedUnitOrder (E.B i) (ofMul
      (Units.map (algebraMap F (E.B i)) (localUniformizer F))) =
      normalizedUnitOrder F (ofMul (localUniformizer F)) := by
    change -WithZero.log (discreteLocalValuation (E.B i)
      (algebraMap F (E.B i) (localUniformizer F : F))) =
        -WithZero.log (discreteLocalValuation F (localUniformizer F : F))
    rw [E.discreteLocalValuation_map]
  unfold localRamificationFactor
  rw [h, normalizedUnitOrder_localUniformizer]
  rfl

/-- In a component field the norm multiplies the normalized order by the degree. -/
theorem normalizedUnitOrder_norm_component (i : E.I) (x : (E.B i)ˣ) :
    normalizedUnitOrder F (ofMul (normUnits F (E.B i) x)) =
      (Module.finrank F (E.B i) : ℤ) * normalizedUnitOrder (E.B i) (ofMul x) := by
  let := E.componentValuativeExtension i
  exact normalizedUnitOrder_norm_of_unramified F (E.B i)
    (E.continuous_componentAlgebraMap i) (E.componentRamificationFactor i) x

/-- Every scalar of normalized order zero is a norm from the étale algebra. -/
theorem mem_norm_range_of_order_zero (x : Fˣ) (hx : normalizedUnitOrder F (ofMul x) = 0) :
    x ∈ (Units.map (Algebra.norm F : E.L →* F)).range := by
  classical
  let : Fintype E.I := Fintype.ofFinite E.I
  let i : E.I := Classical.choice inferInstance
  let := E.componentValuativeExtension i
  have hm : x ∈ normSubgroup F (E.B i) :=
    (mem_normSubgroup_iff_of_localUnramified F (E.B i) (E.continuous_componentAlgebraMap i)
      (E.componentRamificationFactor i) x).mpr (hx ▸ dvd_zero _)
  obtain ⟨y, hy⟩ := hm
  let a : ∀ j : E.I, (E.B j)ˣ := Pi.mulSingle i y
  let u : E.Lˣ := MulEquiv.piUnits.symm a
  have hu (j : E.I) : (u : E.L) j = (a j : E.B j) :=
    congrArg (fun z : ∀ j : E.I, (E.B j)ˣ => (z j : E.B j))
      (MulEquiv.piUnits.apply_symm_apply a)
  refine ⟨u, Units.ext ?_⟩
  change Algebra.norm F (u : E.L) = (x : F)
  rw [Global.AdelicFunctoriality.norm_pi F E.I E.B,
    Finset.prod_eq_single i (fun j _ hj => by
      rw [hu, show a j = 1 by simp [a, Pi.mulSingle_eq_of_ne hj], Units.val_one, map_one])
      (fun hi => (hi (Finset.mem_univ _)).elim), hu, show a i = y by simp [a]]
  exact congrArg Units.val hy

end UnramifiedEtaleCoordinates

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

attribute [local instance] baseCoefficientAlgebra

/-- Coefficient conjugation is an automorphism over the base scalars. -/
def baseConj : D.base.M ≃ₐ[F] D.base.M :=
  { D.base.unitary.coefficientConjugation with
    commutes' := fun x => (D.base.fixedCoefficients (D.base.scalar x)).mpr ⟨x, rfl⟩ }

theorem baseConj_apply (x : D.base.M) :
    D.baseConj x = D.base.unitary.coefficientConjugation x := rfl

/-- The base coefficient algebra is cyclic quadratic. -/
theorem baseConj_cyclic : IsCyclicAlgebra D.baseConj 2 := by
  have hdim : Module.finrank F D.base.M = 2 := D.quadratic
  have hfixed (x : D.base.M) (hx : D.baseConj x = x) : x ∈ (algebraMap F D.base.M).range :=
    (D.base.fixedCoefficients x).mp hx
  refine ⟨Module.finite_of_finrank_eq_succ hdim, hdim, inferInstance, ?_, hfixed⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · apply AlgEquiv.ext
    intro x
    rw [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply, baseConj_apply, baseConj_apply]
    exact funext (D.base.unitary.c_involutive x)
  · intro h
    have hsurj : Function.Surjective (algebraMap F D.base.M) := fun x =>
      hfixed x (by rw [h, AlgEquiv.one_apply])
    let e := LinearEquiv.ofBijective (Algebra.linearMap F D.base.M)
      ⟨D.base.scalar_closedEmbedding.injective, hsurj⟩
    have he := e.finrank_eq
    rw [Module.finrank_self, hdim] at he
    exact (by decide : (1 : ℕ) ≠ 2) he

theorem algebraMap_norm_base (y : D.base.M) :
    algebraMap F D.base.M (Algebra.norm F y) = y * D.baseConj y := by
  have h := D.baseConj_cyclic.prod_powers_eq_algebraMap_norm y
  rw [Finset.prod_range_succ, Finset.prod_range_one, pow_zero, pow_one, AlgEquiv.one_apply] at h
  exact h.symm

/-- In the field case, the base quadratic norm image is the subgroup of even order. -/
theorem mem_base_norm_range_iff_even (hM : IsField D.base.M)
    (x : Fˣ) : x ∈ (Units.map (Algebra.norm F : D.base.M →* F)).range ↔
      Even (normalizedUnitOrder F (ofMul x)) := by
  classical
  let : Field D.base.M := hM.toField
  let : Module.Finite F D.base.M := D.baseConj_cyclic.1
  obtain ⟨w, hw, hall⟩ := D.base.exists_fixedIndex_of_isField hM
  let s : F →+* D.base.unitary.B w := (Pi.evalRingHom _ w).comp D.base.scalar
  let c := D.base.unitary.fixedConj w hw
  have hfix : c (s (x : F)) = s (x : F) := by
    change D.base.unitary.fixedConj w hw (D.base.scalar (x : F) w) = _
    rw [D.base.fixedConj_apply_eval w hw, ← D.baseConj_apply]
    exact congrFun (D.baseConj.commutes (x : F)) w
  have hparity := exists_mul_conj_eq_iff_even_ord c (D.base.unitary.continuous_fixedConj w hw)
    (D.base.unitary.continuous_fixedConj_symm w hw) (D.base.unitary.unramified w hw) hfix
    ((map_ne_zero s).mpr x.ne_zero)
  have hord : (LocalFieldData.ofInstances (D.base.unitary.B w)).ord (s (x : F)) =
      normalizedUnitOrder F (ofMul x) := by
    change -WithZero.log ((D.base.unitary.localData w).discreteValuation
      (D.base.scalar (x : F) w)) = -WithZero.log (discreteLocalValuation F (x : F))
    rw [D.base.discreteValuation_scalar F w hw hall]
    rfl
  rw [hord] at hparity
  constructor
  · rintro ⟨y, hy⟩
    apply hparity.mp
    refine ⟨(y : D.base.M) w, ?_⟩
    rw [show c ((y : D.base.M) w) = D.baseConj (y : D.base.M) w from
      D.base.fixedConj_apply_eval w hw _, ← Pi.mul_apply, ← D.algebraMap_norm_base]
    exact congrArg (fun z : Fˣ => s (z : F)) hy
  · intro hx
    obtain ⟨y, hy⟩ := hparity.mpr hx
    let z : D.base.M := Pi.single w y
    have hz : z w = y := Pi.single_eq_same w y
    have hz0 : z ≠ 0 := by
      intro hz'
      have hy0 : y = 0 := hz.symm.trans (congrFun hz' w)
      exact (map_ne_zero s).mpr x.ne_zero (by simpa [hy0] using hy.symm)
    refine ⟨Units.mk0 z hz0, Units.ext ?_⟩
    apply D.base.scalar_closedEmbedding.injective
    change algebraMap F D.base.M (Algebra.norm F z) = D.base.scalar (x : F)
    rw [D.algebraMap_norm_base]
    apply D.base.eq_of_eval_eq w hall
    rw [Pi.mul_apply, D.baseConj_apply, ← D.base.fixedConj_apply_eval w hw, hz]
    exact hy

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
