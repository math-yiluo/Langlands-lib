import Langlands.Endoscopy.Weighted.ArithmeticTorusHelpers
import Langlands.Endoscopy.Weighted.ArithmeticTorusCarry
import Langlands.Endoscopy.Weighted.ArithmeticTorusCochain
import Langlands.Geometry.Building.Kottwitz.InducedTorusUniformizerFamily
import Langlands.Cohomology.Tate.NormZeroCocycle

/-! # Explicit evaluation of the normalized torus cocycle -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
namespace ArithmeticComparison

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory TensorProduct
open ValuativeRel LocalGalois.Separable Geometry.Building Geometry.Building.Kottwitz
open LocalDuality StableOrbit TwistedConjugacy Ngo.Counting Representation
open ClassFieldTheory.Local TorusPointsTensorGalois

universe u
set_option backward.isDefEq.respectTransparency false

section Evaluation

variable (F E L : Type u) [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
  [IsScalarTower F E L] [Normal F E] [Fintype Gal(E/F)]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (x : cocharacterLattice (baseChanged F E T))

/-- The point of `T(L)` attached to `c : Gal(E/F) → L^×`: the product over `r` of the
cocharacter `r x`, extended to `L`, evaluated at `c r`. -/
def permutationPoint (c : Gal(E/F) → Additive Lˣ) : affinePoints T.toGrp (CommAlgCat.of F L) :=
  (coefficientEvaluation F L T (∑ r, c r ⊗ₜ[ULift.{u} ℤ]
    extendGeometricCocharacters F E L T (cocharacterLattice.galoisRepresentation F E T r x))).toMul

omit [Normal F E] in
theorem permutationPoint_add (c c' : Gal(E/F) → Additive Lˣ) :
    permutationPoint F E L T x (c + c') =
      permutationPoint F E L T x c * permutationPoint F E L T x c' := by
  simp only [permutationPoint, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib,
    map_add, toMul_add]

omit [Normal F E] in
theorem permutationPoint_zero : permutationPoint F E L T x 0 = 1 := by
  have h0 := permutationPoint_add F E L T x 0 0
  rw [add_zero] at h0
  exact mul_eq_left.mp h0.symm

omit [Normal F E] in
theorem permutationPoint_neg (c : Gal(E/F) → Additive Lˣ) :
    permutationPoint F E L T x (-c) = (permutationPoint F E L T x c)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← permutationPoint_add, neg_add_cancel, permutationPoint_zero]

omit [Normal F E] in
theorem permutationPoint_sub (c c' : Gal(E/F) → Additive Lˣ) :
    permutationPoint F E L T x (c - c') =
      permutationPoint F E L T x c * (permutationPoint F E L T x c')⁻¹ := by
  rw [sub_eq_add_neg, permutationPoint_add, permutationPoint_neg]

omit [Normal F E] in
theorem permutationPoint_const
    (hx : ∑ r : Gal(E/F), cocharacterLattice.galoisRepresentation F E T r x = 0)
    (v : Additive Lˣ) : permutationPoint F E L T x (fun _ => v) = 1 := by
  simp only [permutationPoint]
  rw [← TensorProduct.tmul_sum, ← map_sum, hx, map_zero, TensorProduct.tmul_zero, map_zero,
    toMul_zero]

omit [Algebra E L] [IsScalarTower F E L] [Normal F E] [Fintype Gal(E/F)] in
/-- The Galois action on `Additive Lˣ` through `unitsRepresentation` is `Units.map`. -/
theorem unitsRepresentation_ρ_eq_map (h : Gal(L/F)) (v : Additive Lˣ) :
    (unitsRepresentation F L).ρ h v = Additive.ofMul (Units.map h.toMonoidHom v.toMul) := by
  rw [unitsRepresentation_ρ_apply]
  congr 1

omit [Algebra E L] [IsScalarTower F E L] [Normal F E] [Fintype Gal(E/F)] in
/-- The Galois action on `Additive Lˣ`, as a linear map over the lifted integers. -/
def unitsGaloisLinear (h : Gal(L/F)) : Additive Lˣ →ₗ[ULift.{u} ℤ] Additive Lˣ :=
  (Units.map h.toMonoidHom).toAdditive.toIntLinearMap.restrictScalars (ULift.{u} ℤ)

omit [Algebra E L] [IsScalarTower F E L] [Normal F E] [Fintype Gal(E/F)] in
/-- Galois equivariance of `coefficientEvaluation` on the whole tensor product. -/
theorem coefficientEvaluation_map_galois (h : Gal(L/F))
    (z : Additive Lˣ ⊗[ULift.{u} ℤ] cocharacterLattice (baseChanged F L T)) :
    coefficientEvaluation F L T (TensorProduct.map (unitsGaloisLinear F L h)
        ((cocharacterLattice.galoisRepresentation F L T h).restrictScalars (ULift.{u} ℤ)) z) =
      Additive.ofMul (GaloisPoint.conjugate F L T.toGrp h
        (coefficientEvaluation F L T z).toMul) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, toMul_zero, map_one, ofMul_one]
  | tmul v ν =>
    rw [TensorProduct.map_tmul]
    exact coefficientEvaluation_galois_tmul F L T h v ν
  | add a b ha hb =>
    rw [map_add (TensorProduct.map _ _) a b, map_add (coefficientEvaluation F L T), ha, hb,
      map_add (coefficientEvaluation F L T) a b, toMul_add, map_mul, ofMul_mul]

theorem permutationPoint_conj [IsAffine T.X.left] [Normal F L]
    (hL : IsSplitTorus (baseChanged F L T).toGrp) {u₀ : Eˣ} (hu₀ : ¬IsOfFinOrder u₀)
    (h : Gal(L/F)) (c : Gal(E/F) → Additive Lˣ) :
    permutationPoint F E L T x
        (fun r => Additive.ofMul (Units.map h.toMonoidHom
          (c ((AlgEquiv.restrictNormalHom E h)⁻¹ * r)).toMul)) =
      GaloisPoint.conjugate F L T.toGrp h (permutationPoint F E L T x c) := by
  have hsum : (∑ r, Additive.ofMul (Units.map h.toMonoidHom
        (c ((AlgEquiv.restrictNormalHom E h)⁻¹ * r)).toMul) ⊗ₜ[ULift.{u} ℤ]
        extendGeometricCocharacters F E L T (cocharacterLattice.galoisRepresentation F E T r x)) =
      TensorProduct.map (unitsGaloisLinear F L h)
        ((cocharacterLattice.galoisRepresentation F L T h).restrictScalars (ULift.{u} ℤ))
        (∑ r, c r ⊗ₜ[ULift.{u} ℤ]
          extendGeometricCocharacters F E L T (cocharacterLattice.galoisRepresentation F E T r x)) := by
    rw [map_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft (AlgEquiv.restrictNormalHom E h)) _ _
      fun s => ?_).symm
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul, Module.End.mul_apply,
      TensorProduct.map_tmul]
    rw [extendGeometricCocharacters_galois F E L T hL hu₀ (AlgEquiv.restrictNormalHom E h) h
      (fun a => (AlgEquiv.restrictNormal_commutes h E a).symm)]
    rfl
  rw [permutationPoint, permutationPoint, hsum, coefficientEvaluation_map_galois, toMul_ofMul]

variable (K : Type u) [Field K] [Algebra F K] [Algebra E K] [Algebra L K]
  [IsScalarTower F E K] [IsScalarTower F L K] [IsScalarTower E L K]

omit [Normal F E] in
/-- The explicit cocycle of a normalized `2`-cocycle, extended to `K`, is a permutation point
over `L`. -/
theorem relativeExtend_normZeroCochain [IsAffine T.X.left]
    (a : groupCohomology.cocycles₂ (unitsRepresentation F E)) (g : Gal(E/F)) :
    GaloisPoint.relativeExtend F E K T.toGrp (coefficientEvaluation F E T
        (Tate.normZeroCochain (unitsRepresentation F E) (latticeRepresentation F E T) a x g)).toMul =
      GaloisPoint.relativeExtend F L K T.toGrp (permutationPoint F E L T x
        (fun r => Additive.ofMul (Units.map (algebraMap E L).toMonoidHom (a (g, g⁻¹ * r)).toMul))) := by
  rw [← relativeExtend_relativeExtend F E L K T.toGrp]
  congr 1
  rw [Tate.normZeroCochain, InducedCocharacterBasis.relativeExtend_coefficientEvaluation_sum,
    permutationPoint]
  refine congrArg (fun s => (coefficientEvaluation F L T s).toMul) ?_
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun t => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  rfl

end Evaluation

end ArithmeticComparison
end Langlands.Endoscopy.Weighted
