import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationEndpoints
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RepresentationTheory.Basic

/-! # Exterior tensor representations for real segment translation -/

set_option autoImplicit false

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open scoped TensorProduct
open Module
open private exteriorOccurrences from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationEndpoints

abbrev TranslationSubset (n p : ℕ) := Set.powersetCard (Fin n) p

abbrev TranslationWedge (n p : ℕ) := ⋀[ℂ]^p (Fin n → ℂ)

abbrev TranslationTensor (n p m : ℕ) :=
  ⨂[ℂ] _ : Fin m, TranslationWedge n p ⊗[ℂ] Module.Dual ℂ (TranslationWedge n p)

abbrev TranslationTensorIndex (n p m : ℕ) := Fin m → TranslationSubset n p × TranslationSubset n p

private def translationWedgeBasis (n p : ℕ) : Basis (TranslationSubset n p) ℂ (TranslationWedge n p) :=
  (Pi.basisFun ℂ (Fin n)).exteriorPower p

/-- The basis of the translation tensor indexed by exterior and dual exterior monomials. -/
def translationTensorBasis (n p m : ℕ) : Basis (TranslationTensorIndex n p m) ℂ (TranslationTensor n p m) :=
  Basis.piTensorProduct fun _ : Fin m =>
    (translationWedgeBasis n p).tensorProduct (translationWedgeBasis n p).dualBasis

private def standardTranslationRep (n : ℕ) :
    Representation ℂ (Langlands.GeneralLinear n ℂ) (Fin n → ℂ) where
  toFun g := Matrix.toLinAlgEquiv' (g : Matrix (Fin n) (Fin n) ℂ)
  map_one' := map_one Matrix.toLinAlgEquiv'
  map_mul' _ _ := map_mul Matrix.toLinAlgEquiv' _ _

private def wedgeTranslationRep (n p : ℕ) :
    Representation ℂ (Langlands.GeneralLinear n ℂ) (TranslationWedge n p) where
  toFun g := exteriorPower.map p (standardTranslationRep n g)
  map_one' := by
    change exteriorPower.map p (standardTranslationRep n 1) = _
    rw [map_one]
    exact exteriorPower.map_id
  map_mul' g h := by
    change exteriorPower.map p (standardTranslationRep n (g * h)) = _
    rw [map_mul]
    exact exteriorPower.map_comp (standardTranslationRep n h) (standardTranslationRep n g)

/-- The exterior power times its dual, tensored with itself `m` times. -/
def translationTensorRep (n p m : ℕ) :
    Representation ℂ (Langlands.GeneralLinear n ℂ) (TranslationTensor n p m) :=
  let r := wedgeTranslationRep n p
  PiTensorProduct.mapMonoidHom.comp
    { toFun := fun g _ => (r.tprod r.dual) g
      map_one' := funext fun _ => map_one (r.tprod r.dual)
      map_mul' := fun g h => funext fun _ => map_mul (r.tprod r.dual) g h }

private def translationDiagonalUnit {n : ℕ} (a : Fin n → ℂˣ) : Langlands.GeneralLinear n ℂ where
  val := Matrix.diagonal fun i => (a i : ℂ)
  inv := Matrix.diagonal fun i => (↑((a i)⁻¹) : ℂ)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [Units.mul_inv, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [Units.inv_mul, Matrix.diagonal_one]

private theorem inv_translationDiagonalUnit {n : ℕ} (a : Fin n → ℂˣ) :
    (translationDiagonalUnit a)⁻¹ = translationDiagonalUnit (fun i => (a i)⁻¹) := rfl

private theorem standardTranslationRep_diagonal {n : ℕ} (a : Fin n → ℂˣ) (i : Fin n) :
    standardTranslationRep n (translationDiagonalUnit a) (Pi.basisFun ℂ (Fin n) i) =
      (a i : ℂ) • Pi.basisFun ℂ (Fin n) i := by
  change Matrix.toLin' (Matrix.diagonal (fun j => (a j : ℂ))) (Pi.basisFun ℂ (Fin n) i) = _
  rw [Matrix.toLin'_apply]
  ext j
  rw [Matrix.mulVec_diagonal]
  by_cases h : j = i
  · subst j
    simp [Pi.smul_apply, smul_eq_mul]
  · simp [Pi.basisFun_apply, Pi.single_eq_of_ne h, Pi.smul_apply, smul_eq_mul]

private theorem wedgeTranslationRep_diagonal {n p : ℕ} (a : Fin n → ℂˣ) (S : TranslationSubset n p) :
    wedgeTranslationRep n p (translationDiagonalUnit a) (translationWedgeBasis n p S) =
      (∏ i ∈ (S : Finset (Fin n)), (a i : ℂ)) • translationWedgeBasis n p S := by
  let f : Fin p ≃ S.val := (Set.powersetCard.orderIsoOfFin S).toEquiv
  let v (i : Fin p) := Pi.basisFun ℂ (Fin n) (f i)
  change exteriorPower.map p (standardTranslationRep n (translationDiagonalUnit a))
    (translationWedgeBasis n p S) = _
  rw [translationWedgeBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.map_apply_ιMulti]
  change exteriorPower.ιMulti ℂ p (fun i => standardTranslationRep n (translationDiagonalUnit a) (v i)) =
    (∏ i ∈ (S : Finset (Fin n)), (a i : ℂ)) • exteriorPower.ιMulti ℂ p v
  have h (i : Fin p) : standardTranslationRep n (translationDiagonalUnit a) (v i) =
      (a (f i) : ℂ) • v i := standardTranslationRep_diagonal a (f i)
  simp_rw [h]
  rw [AlternatingMap.map_smul_univ]
  congr 1
  calc
    _ = ∏ i : S.val, (a i : ℂ) := Fintype.prod_equiv f _ _ fun _ => rfl
    _ = _ := Finset.prod_coe_sort S.val (fun i : Fin n => (a i : ℂ))

private theorem dualWedgeTranslationRep_diagonal {n p : ℕ} (a : Fin n → ℂˣ)
    (T : TranslationSubset n p) :
    (wedgeTranslationRep n p).dual (translationDiagonalUnit a) ((translationWedgeBasis n p).dualBasis T) =
      (∏ i ∈ (T : Finset (Fin n)), (↑((a i)⁻¹) : ℂ)) • (translationWedgeBasis n p).dualBasis T := by
  let b := translationWedgeBasis n p
  apply b.ext
  intro S
  change b.dualBasis T (wedgeTranslationRep n p (translationDiagonalUnit a)⁻¹ (b S)) = _
  rw [inv_translationDiagonalUnit, wedgeTranslationRep_diagonal]
  by_cases h : T = S
  · subst S
    simp [b]
  · simp [b, h]

private theorem translationTensorRep_diagonal {n p m : ℕ} (a : Fin n → ℂˣ)
    (v : TranslationTensorIndex n p m) :
    translationTensorRep n p m (translationDiagonalUnit a) (translationTensorBasis n p m v) =
      (∏ j, (∏ i ∈ ((v j).1 : Finset (Fin n)), (a i : ℂ)) *
        (∏ i ∈ ((v j).2 : Finset (Fin n)), (↑((a i)⁻¹) : ℂ))) • translationTensorBasis n p m v := by
  rw [translationTensorBasis, Basis.piTensorProduct_apply]
  change PiTensorProduct.map (fun _ : Fin m => ((wedgeTranslationRep n p).tprod
    (wedgeTranslationRep n p).dual) (translationDiagonalUnit a))
      (PiTensorProduct.tprod ℂ (fun j => _)) = _
  simp only [PiTensorProduct.map_tprod, Representation.tprod_apply, Basis.tensorProduct_apply',
    TensorProduct.map_tmul, wedgeTranslationRep_diagonal, dualWedgeTranslationRep_diagonal,
    TensorProduct.smul_tmul_smul]
  rw [MultilinearMap.map_smul_univ]

/-- The diagonal one-parameter family with complex diagonal exponents `z`. -/
def translationDiagonalFlow {n : ℕ} (z : Fin n → ℂ) (t : ℝ) : Langlands.GeneralLinear n ℂ :=
  translationDiagonalUnit fun i => Units.mk0 (Complex.exp ((t : ℂ) * z i)) (Complex.exp_ne_zero _)

private theorem translationWeight_pairing {n m : ℕ} (S T : Fin m → Finset (Fin n))
    (z : Fin n → ℂ) :
    (∑ j, ((∑ i ∈ S j, z i) - (∑ i ∈ T j, z i))) =
      ∑ i, (exteriorTranslationWeight S T i : ℂ) * z i := by
  have h (U : Fin m → Finset (Fin n)) :
      (∑ j, ∑ i ∈ U j, z i) = ∑ i, (exteriorOccurrences U i : ℂ) * z i := by
    simp only [exteriorOccurrences, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [exteriorTranslationWeight, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  rw [h S, h T]

/-- The diagonal flow on every exterior tensor basis vector has the coordinate
weights given by the signed subset occurrences. -/
def RealSegmentTranslationTensorStatement : Prop :=
  ∀ (n p m : ℕ) (v : TranslationTensorIndex n p m) (z : Fin n → ℂ) (t : ℝ),
    let S (j : Fin m) : Finset (Fin n) := (v j).1
    let T (j : Fin m) : Finset (Fin n) := (v j).2
    translationTensorRep n p m (translationDiagonalFlow z t) (translationTensorBasis n p m v) =
      Complex.exp ((t : ℂ) * ∑ i, (exteriorTranslationWeight S T i : ℂ) * z i) •
        translationTensorBasis n p m v

theorem realSegmentTranslationTensor : RealSegmentTranslationTensorStatement := by
  intro n p m v z t S T
  rw [translationDiagonalFlow, translationTensorRep_diagonal]
  congr 1
  simp only [Units.val_mk0, Units.val_inv_eq_inv_val, ← Complex.exp_neg, ← Complex.exp_sum,
    ← Complex.exp_add, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [← translationWeight_pairing S T z, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

#check RealSegmentTranslationTensorStatement

end Langlands.NormalizedIntertwining.Archimedean
