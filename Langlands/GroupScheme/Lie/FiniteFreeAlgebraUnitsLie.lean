import Langlands.GroupScheme.Lie.KernelTargetMaps
import Langlands.GroupScheme.FiniteFreeAlgebraUnitsQuotient
import Langlands.GroupScheme.CorepresentedAffineComparison
import Langlands.BaseChange.Unitary.SimilitudeDualNumberTensor

/-! # The Lie algebra of the unit group scheme of a finite free algebra -/

noncomputable section

set_option autoImplicit false

universe u

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.FiniteFreeAlgebraUnits

open Langlands.Shimura.AlgebraInvolution (dualNumberTensor dualNumberTensor_fst
  dualNumberTensor_epsilonScale_snd)

section Algebra

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]
  {A : Type u} [Ring A] [Algebra R A] {A' : Type u} [Ring A'] [Algebra R A']

/-- The dual number `1 + ε y` as a unit, with inverse `1 - ε y`. -/
def dualUnit (y : S ⊗[R] A) : (DualNumber (S ⊗[R] A))ˣ where
  val := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr y
  inv := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-y)
  val_inv := TrivSqZeroExt.ext (by simp) (by simp)
  inv_val := TrivSqZeroExt.ext (by simp) (by simp)

@[simp] theorem dualUnit_val (y : S ⊗[R] A) :
    (dualUnit y : DualNumber (S ⊗[R] A)) = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr y := rfl

/-- Changing the coefficient algebra `A` commutes with the `ε`-coefficient. -/
theorem dualNumberTensor_map_snd (f : A →ₐ[R] A') (z : DualNumber S ⊗[R] A) :
    (dualNumberTensor (Algebra.TensorProduct.map (AlgHom.id R (DualNumber S)) f z)).snd =
      Algebra.TensorProduct.map (AlgHom.id R S) f (dualNumberTensor z).snd := by
  induction z using TensorProduct.inductionOn with
  | tmul d a => rfl
  | add x y hx hy => simp only [map_add, TrivSqZeroExt.snd_add, hx, hy]

end Algebra

/-- Over a base written `CommRingCat.of R`, the unit group scheme is affine over the base. This is
`groupScheme_isAffineHom`, which instance search does not find for bases of this form. -/
instance groupScheme_isAffineHom_of {R : Type u} [CommRing R] {A : Type u} [Ring A]
    [Algebra (CommRingCat.of R) A] {n : ℕ} (b : Module.Basis (Fin n) (CommRingCat.of R) A) :
    IsAffineHom (groupScheme b).X.hom :=
  groupScheme_isAffineHom b

section GroupScheme

variable {R : CommRingCat.{u}} {A : Type u} [Ring A] [Algebra R A] {n : ℕ}
  (b : Module.Basis (Fin n) R A)

/-- Points of the unit group scheme on an affine test algebra `S` are the units of
`S ⊗[R] A`. -/
def algebraPointsEquiv (S : Type u) [CommRing S] [Algebra R S] :
    Lie.AffinePoints (groupScheme b) S ≃* (S ⊗[R] A)ˣ :=
  Corepresented.affinePointsEquiv (functor R A) (corepresentableBy b) (CommAlgCat.of R S)

variable {S T : Type u} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]

/-- Changing the test algebra changes the coefficients of the unit. -/
theorem algebraPointsEquiv_affineMap (g : S →ₐ[R] T) (x : Lie.AffinePoints (groupScheme b) S) :
    algebraPointsEquiv b T (Lie.affineMap (groupScheme b) g x) =
      Units.map (Algebra.TensorProduct.map g (AlgHom.id R A)).toMonoidHom
        (algebraPointsEquiv b S x) :=
  Corepresented.affinePointsEquiv_naturality (functor R A) (corepresentableBy b)
    (CommAlgCat.ofHom g) x

/-- The coordinates in `(S ⊗[R] A)[ε]` of a dual-number point. -/
def dualCoordinates (x : Lie.AffinePoints (groupScheme b) (DualNumber S)) :
    DualNumber (S ⊗[R] A) :=
  dualNumberTensor (algebraPointsEquiv b (DualNumber S) x : DualNumber S ⊗[R] A)

theorem dualCoordinates_mul (x y : Lie.AffinePoints (groupScheme b) (DualNumber S)) :
    dualCoordinates b (x * y) = dualCoordinates b x * dualCoordinates b y := by
  rw [dualCoordinates, dualCoordinates, dualCoordinates, map_mul, Units.val_mul, map_mul]

/-- The constant coefficient of the dual coordinates is the reduction of the point. -/
theorem dualCoordinates_fst (x : Lie.AffinePoints (groupScheme b) (DualNumber S)) :
    (dualCoordinates b x).fst =
      (algebraPointsEquiv b S (Lie.reduction (groupScheme b) x) : S ⊗[R] A) := by
  rw [dualCoordinates, dualNumberTensor_fst]
  change _ = ((algebraPointsEquiv b S
    (Lie.affineMap (groupScheme b) (TrivSqZeroExt.fstHom R S S) x) : S ⊗[R] A))
  rw [algebraPointsEquiv_affineMap]
  rfl

theorem mem_lieKernel_iff (x : Lie.AffinePoints (groupScheme b) (DualNumber S)) :
    x ∈ lieKernel (groupScheme b) S ↔ (dualCoordinates b x).fst = 1 := by
  rw [dualCoordinates_fst]
  change Lie.reduction (groupScheme b) x = 1 ↔ _
  constructor
  · intro h
    rw [h, map_one, Units.val_one]
  · intro h
    apply (algebraPointsEquiv b S).injective
    rw [map_one]
    exact Units.ext h

/-- The dual-number point with coordinates `1 + ε y`. -/
def lieKernelPoint (y : S ⊗[R] A) : Lie.AffinePoints (groupScheme b) (DualNumber S) :=
  (algebraPointsEquiv b (DualNumber S)).symm
    (Units.map (dualNumberTensor (k := R) (S := S) (A := A)).symm.toMonoidHom (dualUnit y))

theorem dualCoordinates_lieKernelPoint (y : S ⊗[R] A) :
    dualCoordinates b (lieKernelPoint b y) = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr y := by
  unfold dualCoordinates lieKernelPoint
  rw [MulEquiv.apply_symm_apply, Units.coe_map]
  exact AlgEquiv.apply_symm_apply _ _

/-- The Lie algebra of the unit group scheme of `A`, on the test algebra `S`, is `S ⊗[R] A`:
a point of the identity kernel has dual coordinates `1 + ε y`, and corresponds to `y`. -/
def lieKernelEquiv : Additive (lieKernel (groupScheme b) S) ≃ₗ[S] S ⊗[R] A where
  toFun x := (dualCoordinates b x.toMul.val).snd
  map_add' x y := by
    have hx := (mem_lieKernel_iff b _).1 x.toMul.property
    have hy := (mem_lieKernel_iff b _).1 y.toMul.property
    change (dualCoordinates b (x.toMul.val * y.toMul.val)).snd = _
    rw [dualCoordinates_mul, TrivSqZeroExt.snd_mul, hx, hy, one_smul, MulOpposite.op_one,
      one_smul, add_comm]
  map_smul' c x := by
    change (dualCoordinates b (Lie.affineMap (groupScheme b)
      (GeneralLinear.DualNumber.epsilonScaleAlg (R := R) c) x.toMul.val)).snd = c • _
    rw [dualCoordinates, algebraPointsEquiv_affineMap]
    exact dualNumberTensor_epsilonScale_snd c _
  invFun y := Additive.ofMul ⟨lieKernelPoint b y, by
    rw [mem_lieKernel_iff, dualCoordinates_lieKernelPoint]
    simp⟩
  left_inv x := by
    have hx := (mem_lieKernel_iff b _).1 x.toMul.property
    apply Additive.toMul.injective
    apply Subtype.ext
    change lieKernelPoint b (dualCoordinates b x.toMul.val).snd = x.toMul.val
    apply (algebraPointsEquiv b (DualNumber S)).injective
    unfold lieKernelPoint
    rw [MulEquiv.apply_symm_apply]
    apply Units.ext
    rw [Units.coe_map]
    apply (dualNumberTensor (k := R) (S := S) (A := A)).injective
    change dualNumberTensor (dualNumberTensor.symm _) = dualCoordinates b x.toMul.val
    rw [AlgEquiv.apply_symm_apply, dualUnit_val]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, hx]
    · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  right_inv y := by
    change (dualCoordinates b (lieKernelPoint b y)).snd = y
    rw [dualCoordinates_lieKernelPoint]
    simp

@[simp] theorem lieKernelEquiv_apply (x : Additive (lieKernel (groupScheme b) S)) :
    lieKernelEquiv b x = (dualCoordinates b x.toMul.val).snd := rfl

variable {A' : Type u} [Ring A'] [Algebra R A'] {m : ℕ} (b' : Module.Basis (Fin m) R A')
  (f : A →ₐ[R] A')

/-- The homomorphism of unit group schemes induced by `f` acts on points through `f`. -/
theorem algebraPointsEquiv_map (x : Lie.AffinePoints (groupScheme b) S) :
    algebraPointsEquiv b' S (x ≫ (map b b' f).hom.hom) =
      Units.map (Algebra.TensorProduct.map (AlgHom.id R S) f).toMonoidHom
        (algebraPointsEquiv b S x) := by
  let T := (algSpec R).obj (op (CommAlgCat.of R S))
  let e := Corepresented.affineSectionsIso (CommAlgCat.of R S)
  have h1 := Corepresented.map_affineSectionsIso_pointsEquiv (functor R A')
    (corepresentableBy b') (CommAlgCat.of R S) (x ≫ (map b b' f).hom.hom)
  have h2 := Corepresented.map_affineSectionsIso_pointsEquiv (functor R A)
    (corepresentableBy b) (CommAlgCat.of R S) x
  unfold algebraPointsEquiv
  refine h1.symm.trans (Eq.trans ?_ (congrArg
    (Units.map (Algebra.TensorProduct.map (AlgHom.id R S) f).toMonoidHom) h2))
  change (functor R A').map e.hom (pointsEquiv b' T (x ≫ (map b b' f).hom.hom)) =
    Units.map _ ((functor R A).map e.hom (pointsEquiv b T x))
  rw [pointsEquiv_map]
  apply Units.ext
  change Algebra.TensorProduct.map e.hom.hom (AlgHom.id R A')
      (Algebra.TensorProduct.map (AlgHom.id R _) f (pointsEquiv b T x : _ ⊗[R] A)) =
    Algebra.TensorProduct.map (AlgHom.id R S) f
      (Algebra.TensorProduct.map e.hom.hom (AlgHom.id R A) (pointsEquiv b T x : _ ⊗[R] A))
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
    ← Algebra.TensorProduct.map_comp]
  rfl

/-- Under `lieKernelEquiv`, the Lie algebra map of the homomorphism induced by `f` is
`id ⊗ f`. -/
theorem lieKernelEquiv_targetMapLinear (x : Additive (lieKernel (groupScheme b) S)) :
    lieKernelEquiv b' (Lie.targetMapLinear (map b b' f) S x) =
      Algebra.TensorProduct.map (AlgHom.id R S) f (lieKernelEquiv b x) := by
  change (dualCoordinates b' (x.toMul.val ≫ (map b b' f).hom.hom)).snd = _
  rw [dualCoordinates, algebraPointsEquiv_map, Units.coe_map]
  exact dualNumberTensor_map_snd f _

/-- On the base ring itself, the Lie algebra of the unit group scheme of `A` is `A`. -/
def lieKernelEquivBase : Additive (lieKernel (groupScheme b) R) ≃ₗ[R] A :=
  (lieKernelEquiv b (S := R)).trans (TensorProduct.lid R A)

/-- Under `lieKernelEquivBase`, the Lie algebra map of the homomorphism induced by `f` is `f`. -/
theorem lieKernelEquivBase_targetMapLinear (x : Additive (lieKernel (groupScheme b) R)) :
    lieKernelEquivBase b' (Lie.targetMapLinear (map b b' f) R x) = f (lieKernelEquivBase b x) := by
  rw [lieKernelEquivBase, lieKernelEquivBase, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    lieKernelEquiv_targetMapLinear]
  generalize lieKernelEquiv b x = z
  induction z using TensorProduct.inductionOn with
  | tmul r a =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, map_smul]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]

/-- The cokernel of the Lie algebra map of the homomorphism induced by `f` is `A' / f(A)`. -/
def lieCokernelEquiv :
    (Additive (lieKernel (groupScheme b') R) ⧸
        LinearMap.range (Lie.targetMapLinear (map b b' f) R)) ≃ₗ[R]
      A' ⧸ LinearMap.range f.toLinearMap :=
  Submodule.Quotient.equiv _ _ (lieKernelEquivBase b') (by
    have h : (lieKernelEquivBase b' : _ →ₗ[R] A') ∘ₗ Lie.targetMapLinear (map b b' f) R =
        f.toLinearMap ∘ₗ (lieKernelEquivBase b : _ →ₗ[R] A) :=
      LinearMap.ext (lieKernelEquivBase_targetMapLinear b b' f)
    rw [← LinearMap.range_comp, h, LinearEquiv.range_comp])

end GroupScheme

end Langlands.GroupScheme.FiniteFreeAlgebraUnits
