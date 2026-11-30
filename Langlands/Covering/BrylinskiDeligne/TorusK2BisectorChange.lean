import Langlands.Covering.BrylinskiDeligne.TorusK2Cover
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # The cochain for changing the bisector of a split torus cover

For a split torus `T` over a field `F` with cocharacter lattice `Y` and a basis `e` of `Y`
indexed by a finite type, cocharacter evaluation `Fˣ ⊗ Y ≃ T(F)` identifies `T(F)` with tuples
of units: `TorusK2Cover.pointCoordinates` sends `eᵢ(a)` to the tuple with `a` at `i` and `1`
elsewhere, and every point `x` is `∏ᵢ eᵢ(xᵢ)`.

For two bisectors `D`, `D'` of the same quadratic form and a linear order on the index type,
`TorusK2Cover.bisectorDifferenceUpper` is the strictly upper triangular part `U` of the
alternating form `D' - D`, so that `U - Uᵗ = D' - D`, and `TorusK2Cover.bisectorCochain` is the
cochain `x ↦ {x, x}_U` on `T(F)` with values in symbolic Milnor `K₂(F)`, given by the tensor
symbol of `U`. In coordinates it is `∏_{i<j} {xᵢ, xⱼ}^{D'(eᵢ,eⱼ) - D(eᵢ,eⱼ)}`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

universe u v

namespace Langlands.Covering.BrylinskiDeligne.TorusK2Cover

open KTheory

variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {I : Type v} [Fintype I]

local notation "Y" => cocharacterLattice T
local notation "Points" => rationalPoints T.toGrp
set_option hygiene false in
local notation "ZL" => ULift.{u} ℤ

section Coordinates

private def latticeCoordinates (e : Module.Basis I ℤ Y) : Y ≃ₗ[ZL] (I → ZL) :=
  (e.equivFun.restrictScalars ZL).trans
    (LinearEquiv.piCongrRight fun _ =>
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.restrictScalars ZL)

private def pointLinearCoordinates [DecidableEq I] (hT : IsSplitTorus T.toGrp)
    (e : Module.Basis I ℤ Y) : Additive Points ≃ₗ[ZL] (I → Additive Fˣ) :=
  (TorusSymbol.unitsTensorPointEquiv hT).symm.trans
    ((TensorProduct.congr (LinearEquiv.refl ZL (Additive Fˣ)) (latticeCoordinates e)).trans
      (TensorProduct.piScalarRight ZL ZL (Additive Fˣ) I))

/-- The unit coordinates of an actual rational torus point in a cocharacter basis `e`: the
inverse of `(aᵢ) ↦ ∏ᵢ eᵢ(aᵢ)`, obtained from cocharacter evaluation `Fˣ ⊗ Y ≃ T(F)`. -/
def pointCoordinates [DecidableEq I] (hT : IsSplitTorus T.toGrp)
    (e : Module.Basis I ℤ Y) : Points ≃* (I → Fˣ) where
  toFun x i := (pointLinearCoordinates hT e (Additive.ofMul x) i).toMul
  invFun a := ((pointLinearCoordinates hT e).symm (fun i => Additive.ofMul (a i))).toMul
  left_inv x := (pointLinearCoordinates hT e).symm_apply_apply (Additive.ofMul x)
  right_inv a := (pointLinearCoordinates hT e).apply_symm_apply (fun i => Additive.ofMul (a i))
  map_mul' x y := (pointLinearCoordinates hT e).map_add (Additive.ofMul x) (Additive.ofMul y)

/-- The `i`-th coordinate of the evaluated cocharacter `y(a)` is `a ^ eᵢ*(y)`. -/
theorem pointCoordinates_cocharacterPoint [DecidableEq I] (hT : IsSplitTorus T.toGrp)
    (e : Module.Basis I ℤ Y) (y : Y) (a : Fˣ) (i : I) :
    pointCoordinates hT e (TorusSymbol.cocharacterPoint y a) i = a ^ e.repr y i := by
  apply Additive.ofMul.injective
  change pointLinearCoordinates hT e
    (Additive.ofMul (TorusSymbol.cocharacterPoint y a)) i = Additive.ofMul (a ^ e.repr y i)
  rw [← TorusSymbol.unitsTensorPointEquiv_tmul hT]
  unfold pointLinearCoordinates
  erw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
  simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  change (ULift.up (e.equivFun y i) : ZL) • Additive.ofMul a = Additive.ofMul (a ^ e.repr y i)
  rw [ULift.smul_def, Module.Basis.equivFun_apply, ofMul_zpow]

/-- The evaluated basis cocharacter `eᵢ(a)` has coordinate `a` at `i` and `1` elsewhere. -/
@[simp] theorem pointCoordinates_cocharacterPoint_basis [DecidableEq I]
    (hT : IsSplitTorus T.toGrp) (e : Module.Basis I ℤ Y) (i : I) (a : Fˣ) :
    pointCoordinates hT e (TorusSymbol.cocharacterPoint (e i) a) = Pi.mulSingle i a := by
  funext j
  rw [pointCoordinates_cocharacterPoint, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, Pi.mulSingle_eq_same, zpow_one]
  · rw [ite_eq_right hij, Pi.mulSingle_eq_of_ne (Ne.symm hij), zpow_zero]

/-- Every point is the product of the evaluated basis cocharacters at its coordinates. -/
theorem eq_prod_cocharacterPoint [DecidableEq I] (hT : IsSplitTorus T.toGrp)
    (e : Module.Basis I ℤ Y) (x : Points) :
    x = ∏ i, TorusSymbol.cocharacterPoint (e i) (pointCoordinates hT e x i) := by
  apply (pointCoordinates hT e).injective
  simp only [map_prod, pointCoordinates_cocharacterPoint_basis]
  exact (Finset.univ_prod_mulSingle _).symm

private theorem symbol_prod_left (hT : IsSplitTorus T.toGrp) (B : LinearMap.BilinForm ℤ Y)
    {A : Type*} [CommGroup A] (h : Fˣ →* Fˣ →* A) (f : I → Points) (z : Points) :
    TorusSymbol.symbol hT B h (∏ i, f i) z = ∏ i, TorusSymbol.symbol hT B h (f i) z :=
  map_prod (MonoidHom.mk' (fun x => TorusSymbol.symbol hT B h x z)
    (fun x x' => TorusSymbol.symbol_mul_left hT B h x x' z)) f Finset.univ

private theorem symbol_prod_right (hT : IsSplitTorus T.toGrp) (B : LinearMap.BilinForm ℤ Y)
    {A : Type*} [CommGroup A] (h : Fˣ →* Fˣ →* A) (x : Points) (f : I → Points) :
    TorusSymbol.symbol hT B h x (∏ i, f i) = ∏ i, TorusSymbol.symbol hT B h x (f i) :=
  map_prod (MonoidHom.mk' (fun z => TorusSymbol.symbol hT B h x z)
    (fun z z' => TorusSymbol.symbol_mul_right hT B h x z z')) f Finset.univ

end Coordinates

variable [LinearOrder I]
variable {Q : QuadraticForm ℤ (cocharacterLattice T)}

/-- The strictly upper triangular part of the difference of two bisectors: the bilinear form
with entry `D'(eᵢ,eⱼ) - D(eᵢ,eⱼ)` at `(i, j)` for `i < j` and `0` at all other positions. -/
def bisectorDifferenceUpper (e : Module.Basis I ℤ Y) (D D' : Bisector Q) :
    LinearMap.BilinForm ℤ Y :=
  Matrix.toBilin e (Matrix.of fun i j =>
    if i < j then D'.form (e i) (e j) - D.form (e i) (e j) else 0)

theorem bisectorDifferenceUpper_apply_basis (e : Module.Basis I ℤ Y) (D D' : Bisector Q)
    (i j : I) :
    bisectorDifferenceUpper e D D' (e i) (e j) =
      if i < j then D'.form (e i) (e j) - D.form (e i) (e j) else 0 := by
  rw [← LinearMap.BilinForm.toMatrix_apply e (bisectorDifferenceUpper e D D') i j,
    bisectorDifferenceUpper,
    LinearMap.BilinForm.toMatrix_toBilin, Matrix.of_apply]

/-- The difference of two bisectors of the same quadratic form is alternating. -/
theorem bisector_sub_self (D D' : Bisector Q) (y : Y) : D'.form y y - D.form y y = 0 := by
  rw [D.diagonal, D'.diagonal, sub_self]

/-- The difference of two bisectors of the same quadratic form is antisymmetric. -/
theorem bisector_sub_flip (D D' : Bisector Q) (y z : Y) :
    D'.form z y - D.form z y = -(D'.form y z - D.form y z) := by
  have h := congrArg (fun B : LinearMap.BilinForm ℤ Y => B y z)
    (D.polarization_eq.symm.trans D'.polarization_eq)
  change D.form y z + D.form z y = D'.form y z + D'.form z y at h
  linarith

/-- The strictly upper triangular part `U` recovers the alternating difference:
`U - Uᵗ = D' - D`. -/
theorem bisectorDifferenceUpper_sub_flip (e : Module.Basis I ℤ Y) (D D' : Bisector Q) :
    bisectorDifferenceUpper e D D' - (bisectorDifferenceUpper e D D').flip =
      D'.form - D.form := by
  apply LinearMap.ext_basis e e
  intro i j
  change bisectorDifferenceUpper e D D' (e i) (e j) - bisectorDifferenceUpper e D D' (e j) (e i) =
    D'.form (e i) (e j) - D.form (e i) (e j)
  rw [bisectorDifferenceUpper_apply_basis, bisectorDifferenceUpper_apply_basis]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_left hij, ite_eq_right (not_lt_of_gt hij), sub_zero]
  · rw [ite_eq_right (lt_irrefl i), sub_zero, bisector_sub_self]
  · rw [ite_eq_right (not_lt_of_gt hji), ite_eq_left hji, zero_sub, bisector_sub_flip, neg_neg]

/-- The cochain given by the strict upper triangular difference of the bisectors:
`b(x) = {x, x}_U`, the tensor symbol of `U = bisectorDifferenceUpper e D D'` and the Milnor
symbol on the pair `(x, x)`. -/
def bisectorCochain (hT : IsSplitTorus T.toGrp) (e : Module.Basis I ℤ Y)
    (D D' : Bisector Q) (x : Points) : MilnorK2 F :=
  TorusSymbol.symbol hT (bisectorDifferenceUpper e D D') (MilnorK2.symbol F).toPairing x x

@[simp] theorem bisectorCochain_one (hT : IsSplitTorus T.toGrp) (e : Module.Basis I ℤ Y)
    (D D' : Bisector Q) : bisectorCochain hT e D D' 1 = 1 :=
  TorusSymbol.symbol_one_left hT _ _ 1

/-- On an evaluated cocharacter, `b(y(a)) = {a, a} ^ U(y, y)`. -/
@[simp] theorem bisectorCochain_cocharacterPoint (hT : IsSplitTorus T.toGrp)
    (e : Module.Basis I ℤ Y) (D D' : Bisector Q) (y : Y) (a : Fˣ) :
    bisectorCochain hT e D D' (TorusSymbol.cocharacterPoint y a) =
      MilnorK2.symbol F a a ^ bisectorDifferenceUpper e D D' y y :=
  TorusSymbol.symbol_cocharacterPoint hT _ _ y y a a

/-- The cochain in coordinates: with `xᵢ` the coordinates of `x` in the basis `e`,
`b(x) = ∏_{i<j} {xᵢ, xⱼ} ^ (D'(eᵢ,eⱼ) - D(eᵢ,eⱼ))`. -/
theorem bisectorCochain_eq_prod (hT : IsSplitTorus T.toGrp) (e : Module.Basis I ℤ Y)
    (D D' : Bisector Q) (x : Points) :
    bisectorCochain hT e D D' x =
      ∏ i, ∏ j ∈ Finset.univ with i < j,
        MilnorK2.symbol F (pointCoordinates hT e x i) (pointCoordinates hT e x j) ^
          (D'.form (e i) (e j) - D.form (e i) (e j)) := by
  set c := pointCoordinates hT e x
  have hx : x = ∏ i, TorusSymbol.cocharacterPoint (e i) (c i) := eq_prod_cocharacterPoint hT e x
  unfold bisectorCochain
  rw [hx, symbol_prod_left]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [symbol_prod_right, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [TorusSymbol.symbol_cocharacterPoint, bisectorDifferenceUpper_apply_basis]
  split_ifs
  · rfl
  · exact zpow_zero _

end Langlands.Covering.BrylinskiDeligne.TorusK2Cover
