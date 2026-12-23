import Langlands.Endoscopy.TransferFactor.TitsSection
import Langlands.GroupScheme.SpecialLinearBinaryRootGroups
import Langlands.GroupScheme.VectorScalarKernel
import Langlands.GroupScheme.Reductive.SpecialLinearCoroots

/-! # Scaled upper and lower root homomorphisms of the binary special linear group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open SpecialLinear.FinSucc SpecialLinear.BinaryRoot Matrix.SpecialLinearGroup
open scoped _root_.CategoryTheory.MonObj MatrixGroups

variable {K : Type} [Field K] {i j : Fin 2}
local notation "R" => CommRingCat.of K
local notation "D" => splitTorus.commGroupScheme (Spec (CommRingCat.of K)) (ULift (Fin 1))

/-- The root character at a diagonal point is the ratio of the two entries. -/
theorem charValue_rootChar (i j : Fin 2) {Z : Over (Spec (CommRingCat.of K))}
    (z : Z ⟶ (D).X) :
    VectorGroup.charValue (rootChar 1 K i j) Z z =
      ((torusEntry (splitTorus.pointsEquiv (ULift.{0} (Fin 1)) Z z) i *
        (torusEntry (splitTorus.pointsEquiv (ULift.{0} (Fin 1)) Z z) j)⁻¹ : Γ(Z.left, ⊤)ˣ) :
          Γ(Z.left, ⊤)) := by
  let m := fun c : ULift.{0} (Fin 1) => (weightCoord 1 i - weightCoord 1 j) c.down
  have h : rootChar 1 K i j =
      (splitTorus.characterLatticeEquiv K (ULift.{0} (Fin 1))).symm m := rfl
  rw [VectorGroup.charValue, h, splitTorus.pointsEquiv_characterLatticeEquiv_symm,
    ← prod_zpow_weightCoord_sub]

private theorem torusMatrix_transvection {A : Type} [CommRing A]
    (u : ULift.{0} (Fin 1) → Aˣ) (hij : i ≠ j) (c : A) :
    torusMatrix u * transvection hij c * (torusMatrix u)⁻¹ =
      transvection hij (((torusEntry u i * (torusEntry u j)⁻¹ : Aˣ) : A) * c) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  rw [coe_mul, coe_mul, coe_torusMatrix, transvection_coe, transvection_coe]
  ext p q
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hp : i = p ∧ j = q
  · obtain ⟨rfl, rfl⟩ := hp
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, hij,
      ite_false, and_self, ite_true, zero_add, Units.val_mul]
    calc
      _ = ((torusEntry u i : A) * c) * (((torusEntry u j)⁻¹ : Aˣ) : A) *
          (torusEntry u j : A) := by simp [mul_assoc]
      _ = _ := by ring
  · by_cases h : p = q
    · subst q
      simp [hp]
    · simp [hp, h]

/-- The elementary root map with parameter multiplied by `s`. -/
def scaledRoot (hij : i ≠ j) (s : K) :
    AdditiveGroup K ⟶ SpecialLinear.groupScheme (Fin 2) (CommRingCat.of K) :=
  VectorGroup.scalar («R» := CommRingCat.of K) s ≫ rootMap R hij

theorem points_scaledRoot (hij : i ≠ j) (s : K)
    (Z : Over (Spec (CommRingCat.of K))) (c : Γ(Z.left, ⊤)) :
    SpecialLinear.pointsEquiv (Fin 2) R Z
      (VectorGroup.scalarPoint R Z c ≫ (scaledRoot hij s).hom.hom) =
        transvection hij (scalarMap Z s * c) := by
  rw [scaledRoot, Grp.comp_hom_hom, ← Category.assoc, pointsEquiv_rootMap,
    VectorGroup.coordinates_scalar, VectorGroup.coordinates_scalarPoint]

/-- Equivariance on arbitrary test schemes, including nonreduced tests. -/
theorem scaledRoot_equivariant (hij : i ≠ j) (s : K) :
    VectorGroup.IsTorusEquivariant (diagonalTorus 1 R) (scaledRoot hij s)
      (rootChar 1 K i j) := by
  intro Z z c
  apply (SpecialLinear.pointsEquiv (Fin 2) R Z).injective
  rw [map_mul, map_mul, map_inv, pointsEquiv_diagonalTorus, points_scaledRoot,
    points_scaledRoot, charValue_rootChar, torusMatrix_transvection, mul_left_comm]

theorem scaledRoot_lower_equivariant (s : K) :
    VectorGroup.IsTorusEquivariant (diagonalTorus 1 R)
      (scaledRoot (show (1 : Fin 2) ≠ 0 by decide) s) (-(rootChar 1 K 0 1)) := by
  have h : rootChar 1 K 1 0 = -(rootChar 1 K 0 1) := by
    rw [← add_eq_zero_iff_eq_neg, rootChar_add_rootChar, rootChar_self]
  rw [← h]
  exact scaledRoot_equivariant _ _

theorem rationalMatrix_scaledRoot (hij : i ≠ j) (s c : K) :
    rationalMatrixEquiv K (rootPoint (scaledRoot hij s) c) =
      transvection hij (s * c) := by
  rw [rootPoint, scaledRoot, Grp.comp_hom_hom, ← Category.assoc]
  rw [show ∀ z : rationalPoints (AdditiveGroup K),
    rationalMatrixEquiv K (z ≫ (rootMap R hij).hom.hom) = _ from rationalMatrixEquiv_rootMap K hij]
  rw [VectorGroup.coordinates_scalar, VectorGroup.coordinates_scalarPoint]
  simp [scalarMap]

theorem corootChar_zero_one :
    corootChar 1 K 0 1 =
      (splitTorus.cocharacterLatticeEquiv K (ULift.{0} (Fin 1))).symm (fun _ => 1) := by
  change (splitTorus.cocharacterLatticeEquiv K (ULift.{0} (Fin 1))).symm
    (fun c => delta (0 : Fin 2) 1 c.down.castSucc) = _
  congr 1
  funext c
  rw [Subsingleton.elim c (ULift.up 0)]
  decide

theorem torusMatrix_const (v : Kˣ) :
    torusMatrix (fun _ : ULift.{0} (Fin 1) => v) = diag2 (v : K) v.ne_zero := by
  apply Subtype.ext
  rw [coe_torusMatrix, diag2_coe']
  have h₀ : torusEntry (fun _ : ULift.{0} (Fin 1) => v) 0 = v :=
    torusEntry_castSucc _ 0
  have h₁ : torusEntry (fun _ : ULift.{0} (Fin 1) => v) 1 = v⁻¹ := by
    change torusEntry _ (Fin.last 1) = _
    rw [torusEntry, weightCoord_last]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀, h₁, Units.val_inv_eq_inv_val]

/-- The positive coroot has the determinant-one diagonal matrix. -/
theorem rationalMatrix_corootChar (v : Kˣ) :
    rationalMatrixEquiv K
      ((Gm.affinePointsEquiv (𝟙 (Spec R))).symm v ≫
        (CommGroupScheme.groupHom (corootChar 1 K 0 1)).hom.hom ≫
          (diagonalTorus 1 R).hom.hom) = diag2 (v : K) v.ne_zero := by
  let z := (Gm.affinePointsEquiv (𝟙 (Spec R))).symm v
  change Matrix.SpecialLinearGroup.map _
    (SpecialLinear.pointsEquiv (Fin 2) R _
      (z ≫ (CommGroupScheme.groupHom (corootChar 1 K 0 1)).hom.hom ≫
        (diagonalTorus 1 R).hom.hom)) = _
  rw [← Category.assoc, pointsEquiv_diagonalTorus, corootChar_zero_one,
    splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm, map_torusMatrix, ← torusMatrix_const]
  congr 1
  funext c
  rw [zpow_one]
  exact (Gm.affinePointsEquiv (𝟙 (Spec R))).apply_symm_apply v

end Langlands.Endoscopy.EllipticSL2
