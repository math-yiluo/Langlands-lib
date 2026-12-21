import Langlands.Endoscopy.Classical.EvenOrthogonalNonsplitIwasawaProof
import Langlands.GroupScheme.Quaternionic.ScalarEvenReductive
import Langlands.GroupScheme.Quaternionic.ScalarNormOnePoints
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.GroupScheme.HomImageEmbedding

/-! # The even special orthogonal scheme in the coordinates of the binary plane -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Matrix

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel
open GroupScheme Quaternionic Quaternionic.FirstKindInvolution
universe u
variable {F : Type u} [Field F] [CharZero F] (m : ℕ) (d : Fˣ)
local notation "R" => CommRingCat.of F
local notation "J" => gramUnit m d
local notation "Q" => Units.val ((J)⁻¹)
local notation "A" => GroupScheme.GeneralLinear.groupScheme (Coord m) R

/-- The quadratic form on row vectors dual to the column model. -/
def rowForm : (scalar F).QuadraticForms (Coord m) := Submodule.Quotient.mk Q

theorem rowForm_symmetric : (Q)ᵀ = Q := by
  have h : (J).valᵀ = (J).val := Matrix.ext (gramUnit_symm d)
  rw [Matrix.coe_units_inv, Matrix.transpose_nonsing_inv, h]

theorem rowForm_nondegenerate : (scalar F).IsNondegenerateQuadratic (rowForm m d) := by
  change IsUnit (Q + (Q)ᵀ)
  rw [rowForm_symmetric, ← two_smul F, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact IsUnit.mul ((isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : F) ≠ 0)).pow _)
    (Matrix.isUnits_det_units _)

local instance : Nonempty (Coord m) := ⟨mid m⟩

/-- The determinant-one group of the regular even form, for either square class. -/
def scheme := (scalar F).normOneIsometryGroup (rowForm m d)

theorem reductive : IsConnectedReductive (scheme m d) := by
  let : NeZero (2 * (m + 1)) := ⟨by omega⟩
  exact reductive_scalarEven_normOne (m := m+1) (rowForm m d) (rowForm_nondegenerate m d)

local notation "G" => scheme m d
local notation "ρ" => ScalarNormOnePoints.matrix (rowForm m d)

/-- The defining representation on relative test points. -/
def inclusionPoints (T : Over (Spec R)) : (T ⟶ (G).X) →* (T ⟶ (A).X) :=
  (GroupScheme.GeneralLinear.pointsEquiv (Coord m) R T).symm.toMonoidHom.comp (ρ T)

theorem inclusionPoints_naturality {T T' : Over (Spec R)} (a : T' ⟶ T) (x : T ⟶ (G).X) :
    inclusionPoints m d T' (a ≫ x) = a ≫ inclusionPoints m d T x := by
  apply (GroupScheme.GeneralLinear.pointsEquiv (Coord m) R T').injective
  have h (U : Over (Spec R)) (y : U ⟶ (G).X) :
      GroupScheme.GeneralLinear.pointsEquiv (Coord m) R U (inclusionPoints m d U y) = ρ U y :=
    (GroupScheme.GeneralLinear.pointsEquiv (Coord m) R U).apply_symm_apply _
  rw [h, GroupScheme.GeneralLinear.pointsEquiv_naturality, h]
  exact ScalarNormOnePoints.matrix_naturality (rowForm m d) a x

/-- Inclusion into the general linear group in the original matrix order. -/
def embedding : G ⟶ A := homOfPoints (inclusionPoints m d) (inclusionPoints_naturality m d)

theorem points_embedding (T : Over (Spec R)) (x : T ⟶ (G).X) :
    GroupScheme.GeneralLinear.pointsEquiv (Coord m) R T (x ≫ (embedding m d).hom.hom) = ρ T x := by
  rw [embedding, comp_homOfPoints]
  exact (GroupScheme.GeneralLinear.pointsEquiv (Coord m) R T).apply_symm_apply _

instance mono_embedding : Mono (embedding m d).hom.hom := by
  constructor
  intro T x y h
  apply ScalarNormOnePoints.matrix_injective (rowForm m d) T
  rw [← points_embedding, ← points_embedding, h]

theorem closed : IsClosedSubgroup (embedding m d) := by
  let := (reductive m d).connectedSpace
  let := (reductive m d).smooth
  let := (reductive m d).isAffineHom
  let := (isConnectedReductive_generalLinear F (Coord m)).smooth
  exact HomImage.isClosedSubgroup_of_mono _

private theorem row_iff_column {B : Type u} [CommRing B] (g C : GL (Coord m) B) :
    g.val * (C⁻¹).val * g.valᵀ = (C⁻¹).val ↔ g.valᵀ * C.val * g.val = C.val := by
  have h (x y : Matrix (Coord m) (Coord m) B) (z : GL (Coord m) B) :
      x * y = z.val ↔ x * (y * (z⁻¹).val) = 1 := by
    rw [← Matrix.mul_assoc, ← (z⁻¹).isUnit.mul_left_inj (b := x * y) (c := z.val),
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [h, h _ g.val, inv_inv, mul_eq_one_comm]

/-- The equations on all test schemes. The column Gram matrix is obtained
by the structure map of the test. -/
theorem matrix_range (T : Over (Spec R)) (g : GL (Coord m) Γ(T.left, ⊤)) :
    g ∈ (ρ T).range ↔
      g.valᵀ * (J).val.map (scalarMap T) * g.val = (J).val.map (scalarMap T) ∧ g.val.det = 1 := by
  rw [ScalarNormOnePoints.mem_range_matrix_iff (rowForm m d) Q rfl T g]
  let C := Matrix.GeneralLinearGroup.map (scalarMap T) J
  change OrthogonalMatrix.IsAlt (g.val * (Q).map (scalarMap T) * g.valᵀ - (Q).map (scalarMap T)) ∧
      g.val.det = 1 ↔ g.valᵀ * C.val * g.val = C.val ∧ g.val.det = 1
  refine and_congr ?_ Iff.rfl
  have hc : (C⁻¹).val = (Q).map (scalarMap T) := by
    unfold C
    rw [← _root_.map_inv]
    rfl
  rw [← row_iff_column, hc, ← sub_eq_zero]
  let D := (Q).map (scalarMap T)
  let Y := g.val * D * g.valᵀ - D
  have hs : Dᵀ = D := by unfold D; rw [← Matrix.transpose_map, rowForm_symmetric]
  have hy : Yᵀ = Y := by
    simp only [Y, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hs,
      Matrix.mul_assoc]
  change OrthogonalMatrix.IsAlt Y ↔ Y = 0
  constructor
  · intro h
    have h0 := (OrthogonalMatrix.isAlt_iff Y).mp h |>.1
    rw [hy] at h0
    have h2 : IsUnit (2 : Γ(T.left, ⊤)) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : F) ≠ 0)).map (scalarMap T)
    ext i j
    apply h2.mul_right_inj.mp
    rw [two_mul, Matrix.zero_apply, mul_zero]
    exact congrArg (fun M => M i j) h0
  · intro h
    rw [h]
    exact OrthogonalMatrix.isAlt_zero

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
