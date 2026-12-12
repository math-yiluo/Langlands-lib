import Langlands.BaseChange.Unitary.SimilitudeFieldCoefficients
import Langlands.BaseChange.Unitary.SimilitudeMultiplierHilbert90

/-! # Valuations on the coefficient fields of a standard Levi

The scalar map at an exchanged coefficient index identifies one multiplier field
homeomorphically with the coefficient field. At a fixed index the corresponding
comparison passes through the fixed field of conjugation. In the field case these
comparisons show that base extension carries uniformizers to uniformizers. -/

noncomputable section

set_option autoImplicit false

open Topology
open scoped WithZero

namespace Langlands.BaseChange.Unitary

universe u v a b r

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- At an exchanged coefficient index, the scalar factor is a homeomorphic field
isomorphism. Consequently the scalar map from the ground field preserves valuation. -/
theorem SimilitudeModel.discreteValuation_scalar_algebraMap_of_exchanged
    {P : UnramifiedEtaleCoordinates.{a, b} F} (C : SimilitudeModel.{u, v} P.L n)
    (w : C.unitary.W) (hw : C.unitary.bar w ≠ w) (x : F) :
    (C.unitary.localData w).discreteValuation (C.scalar (algebraMap F P.L x) w) =
      (LocalFieldData.ofInstances F).discreteValuation x := by
  classical
  let c := C.unitary.coefficientConjugation
  let p : C.unitary.B w → C.M := Pi.single w
  let q : C.unitary.B w → C.M := fun t => p t + c (p t)
  have hq (t : C.unitary.B w) : c (q t) = q t := by
    change c (p t + c (p t)) = p t + c (p t)
    rw [map_add, C.coefficientConjugation_involutive, add_comm]
  have hqw (t : C.unitary.B w) : q t w = t := by
    change Pi.single w t w + C.unitary.c w (Pi.single w t (C.unitary.bar w)) = t
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hw, map_zero, add_zero]
  have hc : Continuous c :=
    continuous_pi fun i => (C.unitary.continuous_c i).comp (continuous_apply (C.unitary.bar i))
  have hp : Continuous p := continuous_single w
  have hqcont : Continuous q := hp.add (hc.comp hp)
  choose s hs using fun t => (C.fixedCoefficients (q t)).mp (hq t)
  have hscont : Continuous s := C.scalar_closedEmbedding.isEmbedding.continuous_iff.mpr (by
    change Continuous (C.scalar ∘ s)
    rw [show C.scalar ∘ s = q from funext hs]
    exact hqcont)
  obtain ⟨j, hj⟩ := C.exists_scalarAt_single_one w
  let φ := C.scalarFactor w j hj
  have hφs (t : C.unitary.B w) : φ (s t j) = t := by
    rw [show φ (s t j) = C.scalarAt w (s t) from
      (C.scalarAt_eq_scalarFactor w j hj (s t)).symm]
    change C.scalar (s t) w = t
    rw [hs, hqw]
  let ψ : P.B j ≃+* C.unitary.B w :=
    RingEquiv.ofBijective φ ⟨φ.injective, fun t => ⟨s t j, hφs t⟩⟩
  have hψ : Continuous ψ :=
    (continuous_apply w).comp (C.scalar_closedEmbedding.continuous.comp (continuous_single j))
  have hψ' : Continuous ψ.symm := by
    have h : (ψ.symm : C.unitary.B w → P.B j) = fun t => s t j := by
      funext t
      apply ψ.injective
      rw [RingEquiv.apply_symm_apply]
      exact (hφs t).symm
    rw [h]
    exact (continuous_apply j).comp hscont
  change (C.unitary.localData w).discreteValuation (C.scalarAt w (algebraMap F P.L x)) = _
  rw [C.scalarAt_eq_scalarFactor w j hj, ← P.unramified j x]
  exact LocalField.normalizedMultiplicativeValuation_map ψ hψ hψ' (algebraMap F (P.B j) x)

private theorem discreteValuation_map_of_uniformizer {K L : Type*} [Field K] [Field L]
    (TK : LocalFieldData K) (TL : LocalFieldData L) (f : K →+* L)
    (hf : @Continuous K L TK.topology TL.topology f) {π : K}
    (hπ : TK.discreteValuation π = WithZero.exp (-1))
    (hπ' : TL.discreteValuation (f π) = WithZero.exp (-1)) (x : K) :
    TL.discreteValuation (f x) = TK.discreteValuation x := by
  let v := TK.discreteValuation
  let V := TL.discreteValuation.comap f
  change V x = v x
  have hle {y : K} (hy : v y ≤ 1) : V y ≤ 1 :=
    (TL.mem_integers_iff_discreteValuation_le_one _).mp
      (TK.map_mem_integers_of_continuous TL f hf
        ((TK.mem_integers_iff_discreteValuation_le_one _).mpr hy))
  have hunit {y : K} (hy : v y = 1) : V y = 1 := by
    have hy0 : y ≠ 0 := v.ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
    have hpos : 0 < V y := zero_lt_iff.mpr (V.ne_zero_iff.mpr hy0)
    have hi : V y⁻¹ ≤ 1 := hle (by rw [map_inv₀, hy, inv_one])
    rw [map_inv₀] at hi
    exact le_antisymm (hle hy.le) ((inv_le_one₀ hpos).mp hi)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, map_zero]
  have hvx := v.ne_zero_iff.mpr hx
  let k := -WithZero.log (v x)
  let p := π ^ k
  have hp : v p = v x := by
    change v (π ^ k) = v x
    rw [map_zpow₀, show v π = _ from hπ, ← WithZero.exp_zsmul]
    simpa [k, zsmul_eq_mul] using WithZero.exp_log hvx
  have hVp : V p = v p := by
    change V (π ^ k) = v (π ^ k)
    rw [map_zpow₀, map_zpow₀, show V π = _ from hπ', show v π = _ from hπ]
  have hp0 : p ≠ 0 := v.ne_zero_iff.mp (hp ▸ hvx : v p ≠ 0)
  have hy : V (x / p) = 1 := hunit (by rw [map_div₀, hp, div_self hvx])
  have hxy := map_mul V (x / p) p
  rw [div_mul_cancel₀ _ hp0, hy, one_mul, hVp, hp] at hxy
  exact hxy

namespace UnramifiedSimilitudeDatum

variable (E : UnramifiedSimilitudeDatum F n)

/-- Identify a field coefficient algebra with its single component by evaluation. -/
def coefficientFieldEquiv (hE : IsField E.base.M) (i : E.base.unitary.W) :
    E.base.M ≃+* E.base.unitary.B i := by
  classical
  have hinj : Function.Injective (Pi.evalRingHom E.base.unitary.B i) := by
    obtain ⟨j, _, hall⟩ := E.base.exists_fixedIndex_of_isField hE
    intro x y h
    exact E.base.eq_of_eval_eq i (fun k => (hall k).trans (hall i).symm) h
  exact RingEquiv.ofBijective (Pi.evalRingHom _ i)
    ⟨hinj, fun x => ⟨Pi.single i x, Pi.single_eq_same i x⟩⟩

@[simp] theorem coefficientFieldEquiv_apply (hE : IsField E.base.M)
    (i : E.base.unitary.W) (x : E.base.M) : E.coefficientFieldEquiv hE i x = x i := rfl

@[simp] theorem coefficientFieldEquiv_symm_apply [DecidableEq E.base.unitary.W]
    (hE : IsField E.base.M) (i : E.base.unitary.W) (x : E.base.unitary.B i) :
    (E.coefficientFieldEquiv hE i).symm x = Pi.single i x := by
  apply (E.coefficientFieldEquiv hE i).injective
  rw [RingEquiv.apply_symm_apply, E.coefficientFieldEquiv_apply, Pi.single_eq_same]

theorem continuous_coefficientFieldEquiv (hE : IsField E.base.M) (i : E.base.unitary.W) :
    Continuous (E.coefficientFieldEquiv hE i) := continuous_apply i

theorem continuous_coefficientFieldEquiv_symm (hE : IsField E.base.M)
    (i : E.base.unitary.W) : Continuous (E.coefficientFieldEquiv hE i).symm := by
  classical
  show Continuous fun x => (E.coefficientFieldEquiv hE i).symm x
  simpa only [E.coefficientFieldEquiv_symm_apply] using
    (continuous_single i : Continuous fun x : E.base.unitary.B i => (Pi.single i x : E.base.M))

/-- Evaluation at any upper coefficient factor takes ground-field scalars to scalars
of the same normalized valuation. -/
theorem discreteValuation_upperScalar (w : E.upper.unitary.W) (x : F) :
    (E.upper.unitary.localData w).discreteValuation
        (E.upper.scalar (algebraMap F E.extension.L x) w) =
      (LocalFieldData.ofInstances F).discreteValuation x := by
  by_cases hw : E.upper.unitary.bar w = w
  · exact E.upper.discreteValuation_scalar_algebraMap w hw x
  · exact E.upper.discreteValuation_scalar_algebraMap_of_exchanged w hw x

/-- The component field map is continuous for the supplied local field topologies. -/
theorem continuous_componentExtend (w : E.upper.unitary.W) :
    Continuous (E.componentExtend w) := by
  classical
  let i := E.componentSource w
  have h : Continuous fun x : E.base.unitary.B i => E.coefficientExtend (Pi.single i x) w :=
    (continuous_apply w).comp
      (E.coefficientExtend_closed.continuous.comp (continuous_single i))
  convert h using 1
  funext x
  rw [E.coefficientExtend_apply]
  exact (congrArg (E.componentExtend w) (Pi.single_eq_same i x)).symm

/-- Over a coefficient field, each component of the extended coefficient algebra has
ramification index one. -/
theorem discreteValuation_componentExtend_of_isField (hE : IsField E.base.M)
    (w : E.upper.unitary.W) (x : E.base.unitary.B (E.componentSource w)) :
    (E.upper.unitary.localData w).discreteValuation (E.componentExtend w x) =
      (E.base.unitary.localData (E.componentSource w)).discreteValuation x := by
  obtain ⟨i, hi, hall⟩ := E.base.exists_fixedIndex_of_isField hE
  let j := E.componentSource w
  have hj : E.base.unitary.bar j = j := by rw [hall j, hi]
  let π := (LocalFieldData.ofInstances F).uniformizer
  have hπ := (LocalFieldData.ofInstances F).discreteValuation_uniformizer
  have hmap : E.componentExtend w (E.base.scalar π j) =
      E.upper.scalar (algebraMap F E.extension.L π) w := by
    rw [← E.coefficientExtend_apply, E.coefficientExtend_scalar]
  refine discreteValuation_map_of_uniformizer
    (E.base.unitary.localData j) (E.upper.unitary.localData w)
    (E.componentExtend w) (E.continuous_componentExtend w) (π := E.base.scalar π j) ?_ ?_ x
  · rw [E.base.discreteValuation_scalar F j hj (fun k => (hall k).trans (hall j).symm)]
    exact hπ
  · rw [hmap, E.discreteValuation_upperScalar]
    exact hπ

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
