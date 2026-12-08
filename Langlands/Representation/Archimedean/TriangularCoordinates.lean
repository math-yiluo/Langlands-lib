import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Global.RankinSelberg.TriangularDiagonal
import Langlands.Representation.Archimedean.GeneralLinear
import Langlands.Group.GL.UpperUnipotentEntryCoordinates
import Langlands.Representation.RankinSelberg.LastRowCompactOrbitProof

/-! # Haar measure on the upper triangular group of `GL_n(F)`, `F = ℝ, ℂ`, in diagonal-then-unipotent coordinates -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.TriangularCoordinates

open Langlands.Archimedean
open Langlands.GeneralLinear Langlands.GroupScheme.GeneralLinear
open Langlands.Global.RankinSelbergGlobal.GaugeDescent

variable (F : Type) [RCLike F] (n : ℕ)
local notation "I" => Fin n
local notation "G" => GeneralLinear n F
local notation "M" => Matrix I I F
local notation "B" => upperTriangularSubgroup n F
local notation "U" => upperUnipotent n F
local notation "D" => I → Fˣ
local notation "Kc" => unitaryCompact F n

private def diagonalInB : D →* B :=
  (diagonalMatrixUnits F).codRestrict B (fun d => diagonalMatrixUnits_triangular d)

private def unipotentInB : U →* B := Subgroup.inclusion (fun _ hu => hu.1)

@[simp]
private theorem triangularDiagonal_diagonalInB (d : D) :
    triangularDiagonal n F (diagonalInB F n d) = d := triangularDiagonal_diagonal d

@[simp]
private theorem triangularDiagonal_unipotentInB (u : U) :
    triangularDiagonal n F (unipotentInB F n u) = 1 := by
  funext i
  exact Units.ext (u.property.2 i)

private theorem continuous_diagonalInB : Continuous (diagonalInB F n) := by
  apply IsInducing.subtypeVal.continuous_iff.2
  apply Units.continuous_iff.2
  have h (d : D) :
      ((diagonalInB F n d : B).val : G).val = Matrix.diagonal (fun i => (d i : F)) := rfl
  have hh : Continuous (fun d : D => ((diagonalInB F n d : B).val : G).val) := by
    simp_rw [h]
    exact (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_diagonal
  exact ⟨hh, by
    change Continuous (fun d : D => (((diagonalInB F n d : B).val)⁻¹ : G).val)
    simpa only [← Subgroup.coe_inv, ← map_inv, Function.comp_def] using hh.comp continuous_inv⟩

private theorem continuous_unipotentInB : Continuous (unipotentInB F n) :=
  IsInducing.subtypeVal.continuous_iff.2 continuous_subtype_val

private def removeTriangularDiagonal (b : B) : U :=
  let c := (diagonalInB F n (triangularDiagonal n F b))⁻¹ * b
  ⟨c.val, c.property, fun i => by
    have h : triangularDiagonal n F c = 1 := by
      simp [c]
    exact congrArg (fun d : D => (d i : F)) h⟩

private theorem continuous_removeTriangularDiagonal : Continuous (removeTriangularDiagonal F n) := by
  apply IsInducing.subtypeVal.continuous_iff.2
  change Continuous (fun b : B => (((diagonalInB F n (triangularDiagonal n F b))⁻¹ * b : B).val))
  exact continuous_subtype_val.comp
    (((continuous_diagonalInB F n).comp continuous_triangularDiagonal).inv.mul continuous_id)

/-- The Borel multiplication map with the diagonal factor on the left. -/
def triangularCoordinates : (D × U) ≃ₜ B where
  toFun p := diagonalInB F n p.1 * unipotentInB F n p.2
  invFun b := (triangularDiagonal n F b, removeTriangularDiagonal F n b)
  left_inv p := by
    have h : triangularDiagonal n F (diagonalInB F n p.1 * unipotentInB F n p.2) = p.1 := by simp
    apply Prod.ext h
    apply Subtype.ext
    simp only [removeTriangularDiagonal, h, inv_mul_cancel_left]
    rfl
  right_inv b := by
    apply Subtype.ext
    change (diagonalInB F n (triangularDiagonal n F b)).val *
      ((diagonalInB F n (triangularDiagonal n F b))⁻¹ * b : B).val = b.val
    rw [← Subgroup.coe_mul, mul_inv_cancel_left]
  continuous_toFun :=
    ((continuous_diagonalInB F n).comp continuous_fst).mul
      ((continuous_unipotentInB F n).comp continuous_snd)
  continuous_invFun :=
    continuous_triangularDiagonal.prodMk (continuous_removeTriangularDiagonal F n)

@[simp]
theorem triangularCoordinates_apply (p : D × U) :
    (triangularCoordinates F n p).val = diagonalMatrixUnits F p.1 * p.2.val := rfl

private def triangularLeftCorrection (b : B) (d : D) : U :=
  ((triangularCoordinates F n).symm (b * triangularCoordinates F n (d, 1))).2

private theorem triangularCoordinates_left_mul (b : B) (p : D × U) :
    (triangularCoordinates F n).symm (b * triangularCoordinates F n p) =
      (triangularDiagonal n F b * p.1, triangularLeftCorrection F n b p.1 * p.2) := by
  have h (d : D) (u : U) : triangularDiagonal n F (b * triangularCoordinates F n (d, u)) =
      triangularDiagonal n F b * d := by
    change triangularDiagonal n F (b * (diagonalInB F n d * unipotentInB F n u)) = _
    simp
  obtain ⟨d, u⟩ := p
  apply Prod.ext (h d u)
  apply Subtype.ext
  have h1 := h d 1
  change ((diagonalInB F n (triangularDiagonal n F (b * triangularCoordinates F n (d, u))))⁻¹ *
      (b * triangularCoordinates F n (d, u)) : B).val =
    ((diagonalInB F n (triangularDiagonal n F (b * triangularCoordinates F n (d, 1))))⁻¹ *
      (b * triangularCoordinates F n (d, 1)) : B).val * u.val
  rw [h d u, h1]
  change _ = (_ : B).val * (unipotentInB F n u).val
  rw [← Subgroup.coe_mul]
  congr 1
  change _ * (b * (diagonalInB F n d * unipotentInB F n u)) =
    (_ * (b * (diagonalInB F n d * unipotentInB F n 1))) * unipotentInB F n u
  rw [map_one, mul_one]
  group

local instance triangularMatrixSecondCountable : SecondCountableTopology M :=
  inferInstanceAs (SecondCountableTopology (I → I → F))
local instance triangularGLSecondCountable : SecondCountableTopology G :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology
local instance triangularUnitsSecondCountable : SecondCountableTopology (Fˣ) :=
  (show IsEmbedding (Units.val : Fˣ → F) from Units.isEmbedding_val₀).isInducing.secondCountableTopology
local instance triangularGLMeasurable : MeasurableSpace G := borel _
local instance triangularGLBorel : BorelSpace G := ⟨rfl⟩
local instance triangularUnitsMeasurable : MeasurableSpace (Fˣ) := borel _
local instance triangularUnitsBorel : BorelSpace (Fˣ) := ⟨rfl⟩

theorem triangularCoordinates_map_isHaar
    (μD : Measure D) [μD.IsHaarMeasure] [SFinite μD]
    (μU : Measure U) [μU.IsHaarMeasure] [SFinite μU] :
    ((μD.prod μU).map (triangularCoordinates F n)).IsHaarMeasure := by
  let e := triangularCoordinates F n
  let μB := (μD.prod μU).map e
  have he : Measurable (e : D × U → B) := e.continuous.measurable
  let : IsFiniteMeasureOnCompacts μB := IsFiniteMeasureOnCompacts.map (μD.prod μU) e
  let : IsOpenPosMeasure μB := e.continuous.isOpenPosMeasure_map e.surjective
  refine { map_mul_left_eq_self := fun b => ?_ }
  have hc : Continuous (triangularLeftCorrection F n b) :=
    continuous_snd.comp (e.symm.continuous.comp (continuous_const.mul
      (e.continuous.comp (continuous_id.prodMk continuous_const))))
  have hm : Measurable (fun p : D × U => triangularLeftCorrection F n b p.1 * p.2) :=
    ((hc.comp continuous_fst).mul continuous_snd).measurable
  have ht := (measurePreserving_mul_left μD (triangularDiagonal n F b)).skew_product
    hm (Filter.Eventually.of_forall fun d =>
      (measurePreserving_mul_left μU (triangularLeftCorrection F n b d)).map_eq)
  have hmul : Measurable (fun c : B => b * c) := (continuous_const.mul continuous_id).measurable
  have hfun : (fun c : B => b * c) ∘ e =
      e ∘ (fun p : D × U => (triangularDiagonal n F b * p.1,
        triangularLeftCorrection F n b p.1 * p.2)) := by
    funext p
    exact (e.apply_symm_apply (b * e p)).symm.trans
      (congrArg e (triangularCoordinates_left_mul F n b p))
  change μB.map (fun c : B => b * c) = μB
  dsimp only [μB]
  rw [Measure.map_map hmul he, hfun, ← Measure.map_map he ht.measurable, ht.map_eq]

end Langlands.Archimedean.TriangularCoordinates
