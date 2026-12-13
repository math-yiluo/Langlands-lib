import Langlands.BaseChange.Unitary.SimilitudeElementaryFunctions
import Langlands.BaseChange.Unitary.SimilitudeJacquet
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ParabolicModulus
import Langlands.BaseChange.Unitary.SimilitudeRegularLevel
import Langlands.BaseChange.Unitary.SimilitudeScalarValuation
import Langlands.BaseChange.Unitary.SimilitudeTorusLattice
import Langlands.Representation.Jacquet.DiagonalIwahoriContraction

/-! # A strictly positive diagonal parameter for the similitude Borel -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open Langlands.GeneralLinear Langlands.Jacquet
open scoped WithZero

universe u v w

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{v,w} n)

private def orbitUniformizer (i : D.W) : D.B i := by
  classical
  exact if h : D.bar i = i then ((D.unramified i h).2.choose : D.B i)
    else (D.localData i).uniformizer

private theorem discreteValuation_orbitUniformizer (i : D.W) :
    (D.localData i).discreteValuation (D.orbitUniformizer i) = WithZero.exp (-1) := by
  classical
  by_cases h : D.bar i = i
  · rw [orbitUniformizer, dite_eq_left h]
    exact (D.unramified i h).2.choose_spec
  · rw [orbitUniformizer, dite_eq_right h, LocalFieldData.discreteValuation_uniformizer]

private theorem fixedConj_orbitUniformizer {i : D.W} (h : D.bar i = i) :
    D.fixedConj i h (D.orbitUniformizer i) = D.orbitUniformizer i := by
  classical
  rw [orbitUniformizer, dite_eq_left h]
  exact (D.unramified i h).2.choose.property

/-- Every coefficient datum has a conjugation-invariant tuple of uniformizers. -/
theorem exists_coefficientUniformizer :
    ∃ a : D.Coefficients, D.coefficientConjugation a = a ∧
      ∀ i, (D.localData i).discreteValuation (a i) = WithZero.exp (-1) := by
  let e := Finite.equivFin D.W
  let a : D.Coefficients := fun i =>
    if e (D.bar i) < e i then D.c i (D.orbitUniformizer (D.bar i)) else D.orbitUniformizer i
  have hbar (i : D.W) : D.bar (D.bar i) = i := D.bar_involutive i
  refine ⟨a, funext fun i => ?_, fun i => ?_⟩
  · rcases lt_trichotomy (e (D.bar i)) (e i) with h | h | h
    · have h' : ¬ e (D.bar (D.bar i)) < e (D.bar i) := by
        rw [hbar]
        exact h.not_gt
      change D.c i (a (D.bar i)) = a i
      simp only [a, ite_eq_left h, ite_eq_right h']
    · have hf := e.injective h
      rw [D.coefficientConjugation_apply_of_fixed a i hf]
      simpa only [a, ite_eq_right (by rw [hf]; exact lt_irrefl _ : ¬ e (D.bar i) < e i)] using
        D.fixedConj_orbitUniformizer hf
    · have h' : e (D.bar (D.bar i)) < e (D.bar i) := by rwa [hbar]
      change D.c i (a (D.bar i)) = a i
      simp only [a, ite_eq_right h.not_gt, ite_eq_left h']
      exact D.c_involutive D.orbitUniformizer i
  · change (D.localData i).discreteValuation
      (if e (D.bar i) < e i then D.c i (D.orbitUniformizer (D.bar i)) else D.orbitUniformizer i) = _
    split
    · rw [show (D.localData i).discreteValuation (D.c i (D.orbitUniformizer (D.bar i))) =
        (D.localData (D.bar i)).discreteValuation (D.orbitUniformizer (D.bar i)) from
        Langlands.LocalField.normalizedMultiplicativeValuation_map (D.c i)
          (D.continuous_c i) (D.continuous_c_symm i) _]
      exact D.discreteValuation_orbitUniformizer (D.bar i)
    · exact D.discreteValuation_orbitUniformizer i

end UnramifiedUnitaryDatum

namespace SimilitudeModel

variable {S : Type u} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel.{v,w} S n)

/-- The multiplier algebra contains a scalar unit whose components are uniformizers. -/
theorem exists_scalarUniformizer :
    ∃ π : Sˣ, ∀ i, (C.unitary.localData i).discreteValuation (C.scalar (π : S) i) =
      WithZero.exp (-1) := by
  obtain ⟨a, ha, hv⟩ := C.unitary.exists_coefficientUniformizer
  have ha0 (i : C.unitary.W) : a i ≠ 0 :=
    ((C.unitary.localData i).discreteValuation.ne_zero_iff).1
      ((hv i).trans_ne WithZero.exp_ne_zero)
  let b : C.M := fun i => (a i)⁻¹
  have hb : C.unitary.coefficientConjugation b = b := by
    funext i
    change C.unitary.c i ((a (C.unitary.bar i))⁻¹) = (a i)⁻¹
    rw [map_inv₀, show C.unitary.c i (a (C.unitary.bar i)) = a i from congrFun ha i]
  obtain ⟨s, hs⟩ := (C.fixedCoefficients a).mp ha
  obtain ⟨t, ht⟩ := (C.fixedCoefficients b).mp hb
  have hst : s * t = 1 := by
    apply C.scalar_closedEmbedding.injective
    rw [map_mul, map_one, hs, ht]
    funext i
    exact mul_inv_cancel₀ (ha0 i)
  obtain ⟨π, hπ⟩ := IsUnit.of_mul_eq_one t hst
  exact ⟨π, fun i => by rw [hπ, hs, hv]⟩

/-- In the original valuation of each coefficient field, a scalar uniformizer has value
strictly below one. -/
theorem valuation_scalarUniformizer_lt_one {π : Sˣ}
    (hπ : ∀ i, (C.unitary.localData i).discreteValuation (C.scalar (π : S) i) =
      WithZero.exp (-1)) (i : C.unitary.W) :
    ValuativeRel.valuation (C.unitary.B i) (C.scalar (π : S) i) < 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (C.unitary.B i)
  apply e.toOrderIso.lt_iff_lt.mp
  change (C.unitary.localData i).discreteValuation (C.scalar (π : S) i) < e 1
  rw [hπ, map_one, WithZero.exp_lt_one_iff]
  decide

/-- The standard Levi shape of the diagonal torus. -/
def borelShape : StandardLeviShape C.unitary where
  blocks _ := BlockShape.singletons n
  reverseBlocks _ := rfl

@[simp]
theorem standardLevi_borelShape : C.standardLevi C.borelShape = C.T := by
  ext g
  rw [C.mem_standardLevi_iff, C.mem_T_iff_toPi]
  exact forall_congr' fun i => mem_singletonsLevi_iff (C.toPi g i)

@[simp]
theorem standardRadical_borelShape : C.standardRadical C.borelShape = C.N := by
  ext g
  rw [C.mem_N_iff_toPi_mem_piUpper]
  change (∀ i ∈ Set.univ, C.toPi g i ∈ (BlockShape.singletons n).unipotentSubgroup _) ↔
    ∀ i ∈ Set.univ, C.toPi g i ∈ upperUnipotent n (C.unitary.B i)
  simp only [BlockShape.singletons_unipotentSubgroup]

@[simp]
theorem standardOppositeRadical_borelShape :
    C.standardOppositeRadical C.borelShape = C.oppositeRadical := by
  ext g
  rw [C.mem_oppositeRadical_iff]
  change (∀ i ∈ Set.univ, C.toPi g i ∈ (BlockShape.singletons n).oppositeUnipotentSubgroup _) ↔
    ∀ i ∈ Set.univ, C.toPi g i ∈ lowerUnipotent n (C.unitary.B i)
  simp only [singletons_opposite_eq_lowerUnipotent]

/-- The diagonal with exponents `i.rev - i` is a strictly positive Borel parameter. -/
def borelPositiveParameter (π : Sˣ) : C.PositiveElementaryParameter π where
  t := ⟨C.contractingDiagonal π, C.contractingDiagonal_mem_T π⟩
  weight _ := contractingExponent
  positive _ := by
    intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · obtain ⟨m, _, hm⟩ := exists_contractingExponent_sub h
      apply sub_nonneg.mp
      rw [hm]
      exact Int.natCast_nonneg _
    · exact le_rfl
  diagonal i j := by
    rw [C.linearMatrix_apply]
    change C.scalarDiagonal _ i j j = _
    rw [C.scalarDiagonal_apply, ite_eq_left rfl]
  shape := C.borelShape
  weight_eq_iff _ i j := by
    have hblock (a : Fin n) : (BlockShape.singletons n).coordinateBlock a = a := by
      have hindex : (BlockShape.singletons n).index a (0 : Fin 1) = a :=
        BlockShape.singletons_index a 0
      exact (congrArg (BlockShape.singletons n).coordinateBlock hindex).symm.trans
        ((BlockShape.singletons n).coordinateBlock_index_eq a (0 : Fin 1))
    change contractingExponent i = contractingExponent j ↔
      (BlockShape.singletons n).coordinateBlock i = (BlockShape.singletons n).coordinateBlock j
    rw [hblock i, hblock j]
    refine ⟨fun h => ?_, fun h => congrArg contractingExponent h⟩
    rcases lt_trichotomy i j with hij | hij | hij
    · obtain ⟨m, hm, he⟩ := exists_contractingExponent_sub hij
      rw [h, sub_self] at he
      omega
    · exact hij
    · obtain ⟨m, hm, he⟩ := exists_contractingExponent_sub hij
      rw [h, sub_self] at he
      omega

end SimilitudeModel
end Langlands.BaseChange.Unitary
