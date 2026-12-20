import Langlands.Endoscopy.Generic.SliceModulus

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory MeasureTheory.Measure

universe f m t

namespace SliceModulus

variable {F : Type f} [NontriviallyNormedField F]
  {M : Type m} [NormedAddCommGroup M] [NormedSpace F M]
  {T : Type t} [NormedAddCommGroup T] [NormedSpace F T]

private theorem involution [ProperSpace M] [MeasurableSpace M] [BorelSpace M]
    (A : M ≃L[F] M) (h : Function.Involutive A) :
    addEquivAddHaarChar A.toContinuousAddEquiv = 1 := by
  let a := A.toContinuousAddEquiv
  have ha : a.trans a = ContinuousAddEquiv.refl M := by ext x; exact h x
  have he : addEquivAddHaarChar a * addEquivAddHaarChar a = 1 := by
    rw [← addEquivAddHaarChar_trans, ha, addEquivAddHaarChar_refl]
  apply NNReal.eq
  apply (mul_self_inj_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mp
  simpa using congrArg (fun x : NNReal => (x : ℝ)) he

private theorem product [ProperSpace M] [MeasurableSpace M] [BorelSpace M]
    [ProperSpace T] [MeasurableSpace T] [BorelSpace T] (C : M ≃L[F] M) :
    addEquivAddHaarChar (C.prodCongr (ContinuousLinearEquiv.refl F T)).toContinuousAddEquiv =
      addEquivAddHaarChar C.toContinuousAddEquiv := by
  let μ : Measure M := addHaar
  let ν : Measure T := addHaar
  let c := C.toContinuousAddEquiv
  let d := (C.prodCongr (ContinuousLinearEquiv.refl F T)).toContinuousAddEquiv
  have hs : addEquivAddHaarChar c • (μ.prod ν).map d = μ.prod ν := by
    change addEquivAddHaarChar c • (μ.prod ν).map (Prod.map c id) = _
    rw [← Measure.map_prod_map μ ν (show Measurable c from c.continuous.measurable) measurable_id,
      Measure.map_id, ← Measure.prod_smul_left, addEquivAddHaarChar_smul_map]
  have : ((μ.prod ν).map d).IsAddHaarMeasure := d.isAddHaarMeasure_map _
  rw [addEquivAddHaarChar_eq (μ.prod ν)]
  change addHaarScalarFactor (μ.prod ν) ((μ.prod ν).map d) = addEquivAddHaarChar c
  conv => lhs; arg 1; rw [← hs]
  rw [addHaarScalarFactor_smul, addHaarScalarFactor_self, smul_eq_mul, mul_one]

private def exchange (M T : Type*) [NormedAddCommGroup M] [NormedSpace F M]
    [NormedAddCommGroup T] [NormedSpace F T] : ((M × T) × T) ≃L[F] ((M × T) × T) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def reflect (M : Type*) [NormedAddCommGroup M] [NormedSpace F M]
    (D : T →L[F] T) : ((M × T) × T) ≃L[F] ((M × T) × T) where
  toFun p := (p.1, D p.1.2 - p.2)
  invFun p := (p.1, D p.1.2 - p.2)
  left_inv p := Prod.ext rfl (sub_sub_cancel _ _)
  right_inv p := Prod.ext rfl (sub_sub_cancel _ _)
  map_add' p q := by simp [add_sub_add_comm]
  map_smul' a p := by simp [smul_sub]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end SliceModulus

open SliceModulus in
theorem sliceModulus : SliceModulusStatement.{f,m,t} := by
  intro F _ M _ _ _ T _ _ _ _ _ _ _ C D
  let J := exchange (F := F) M T
  let R := reflect M (0 : T →L[F] T)
  let U := reflect M D
  let I := ContinuousLinearEquiv.refl F T
  refine ⟨(J.trans R).trans U, (C.prodCongr I).prodCongr I, ?_, fun _ _ _ => rfl, ?_, ?_⟩
  · intro x y z
    change ((x,z), D z - (0 - y)) = _
    simp [add_comm]
  · have hJ := involution J (fun _ => rfl)
    have hR := involution R R.left_inv
    have hU := involution U U.left_inv
    change addEquivAddHaarChar ((J.toContinuousAddEquiv.trans R.toContinuousAddEquiv).trans
      U.toContinuousAddEquiv) = 1
    rw [addEquivAddHaarChar_trans, addEquivAddHaarChar_trans, hJ, hR, hU, one_mul, one_mul]
  · exact (product (T := T) (C.prodCongr I)).trans (product (T := T) C)

end Langlands.Endoscopy.Generic
