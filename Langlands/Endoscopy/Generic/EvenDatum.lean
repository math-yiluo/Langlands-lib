import Langlands.Endoscopy.Generic.EvenShift
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof
import Langlands.HarmonicAnalysis.CharacterTransport

/-! # The pinned Whittaker datum on the rational even orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal EvenOrthogonal.MatrixModel GeneralLinear
open SelfDualBlocks
open EvenShift HarmonicAnalysis
open scoped _root_.Matrix

variable {F : Type} [Field F] [CharZero F] (m : ℕ) (d : Fˣ)

/-- Put the rational axes in the order used for the pinned matrix model. -/
def evenModel : evenPoints m d →* points m d :=
  let e := Comparison.coordEquiv m
  let R := (Units.map (Matrix.reindexAlgEquiv F F e).toRingEquiv.toMonoidHom).comp
    (evenPoints m d).subtype
  R.codRestrict (points m d) (by
    intro g
    have he : (R g).val = Matrix.reindex e e g.val.val := rfl
    rw [mem_points_iff, twist_eq_self_iff]
    refine ⟨?_, ?_⟩
    · rw [he, Comparison.gramUnit_eq]
      simp only [e, Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
        g.property.1]
    · rw [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply,
        he, Matrix.det_reindex_self, g.property.2, Units.val_one])

/-- The pinned upper unipotent subgroup in the rational coordinates. -/
def evenUnipotent : Subgroup (evenPoints m d) :=
  (unipotent m d).comap (evenModel m d)

/-- Pull back the pinned character with its additive character scaled by `c`. -/
def evenWhittaker [TopologicalSpace F] [IsTopologicalRing F]
    (ψ : UnitaryAdditiveCharacter F) (c : Fˣ) : evenUnipotent m d →* ℂˣ :=
  (whittaker m d (ψ.scale c).complex).comp ((evenModel m d).subgroupComap (unipotent m d))

/-- The block lower triangular subgroup, with one binary middle block. -/
def evenOpposite : Subgroup (evenPoints m d) where
  carrier := {g | g.val.val.BlockTriangular (OrderDual.toDual ∘ level)}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' ha hb := ha.mul hb
  inv_mem' := by
    intro g hg
    let := g.val.invertible
    change (g.val⁻¹).val.BlockTriangular (OrderDual.toDual ∘ level)
    simpa only [Matrix.GeneralLinearGroup.coe_inv] using
      Matrix.blockTriangular_inv_of_blockTriangular hg

/-- The matrix identification is topological, and both subgroup conditions
and the Whittaker character admit formulas in the rational levels. -/
def EvenDatumStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (d : Fˣ),
    let G := evenPoints m d
    let U := evenUnipotent m d
    let Q := evenOpposite m d
    IsHomeomorph (evenModel m d) ∧ IsClosed (U : Set G) ∧ IsClosed (Q : Set G) ∧
      (∀ g : G, g ∈ U ↔ ∀ i j, level j ≤ level i → g.val.val i j = (1 : Matrix _ _ F) i j) ∧
      (∀ g : G, g ∈ Q ↔ ∀ i j, level i < level j → g.val.val i j = 0) ∧
      ∀ (ψ : UnitaryAdditiveCharacter F) (c : Fˣ),
        IsLocallyConstant (evenWhittaker m d ψ c) ∧ ∀ u : U,
        evenWhittaker m d ψ c u =
          Circle.toUnits (ψ ((c : F) * ∑ i : Fin m, u.val.val.val (left i) (next i)))

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.EvenDatumStatement
