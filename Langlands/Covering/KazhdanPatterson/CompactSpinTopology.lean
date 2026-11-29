import Langlands.Covering.KazhdanPatterson.RealCliffordSpin
import Langlands.Covering.KazhdanPatterson.RealSLRetraction
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Covering.Quotient

/-! # Compactness and covering charts for the real Clifford spin group -/

namespace Langlands.KazhdanPatterson

open Langlands.QuadraticForm (CliffordSpinLift cliffordOrthogonalBasis cliffordScalarCoordinate_one
  cliffordScalarCoordinate_reverse_mul)
open CliffordAlgebra Set Topology
open Matrix (specialOrthogonalGroup)
open scoped BigOperators

noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable (m : ℕ)

local notation "Q" => (realSpinForm m)
local notation "A" => (CliffordAlgebra (realSpinForm m))
local notation "Spin" => (RealCliffordSpin m)
local notation "SO" => (specialOrthogonalGroup (Fin m) ℝ)

private noncomputable def spinBasis : Module.Basis (Finset (Fin m)) ℝ A :=
  cliffordOrthogonalBasis Q (Pi.basisFun ℝ (Fin m))

noncomputable local instance : TopologicalSpace A := moduleTopology ℝ A
local instance : Module.Finite ℝ A := Module.Finite.of_basis (spinBasis m)
local instance : IsTopologicalRing A := IsModuleTopology.isTopologicalRing ℝ A

private noncomputable def cliffordCoordinates : A ≃ₜ (Finset (Fin m) → ℝ) where
  __ := (spinBasis m).equivFun.toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap (spinBasis m).equivFun.toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap (spinBasis m).equivFun.symm.toLinearMap

local instance : T2Space A := (cliffordCoordinates m).isEmbedding.t2Space

private def unitCoordinate (s : Spin) : A := CliffordSpinLift.unit Q s

private noncomputable def spinCoordinates (s : Spin) : A × SO :=
  (unitCoordinate m s, realCliffordSpinProjection m s)

/-- The real Clifford spin topology is the topology of its unit and matrix coordinates. -/
noncomputable instance realCliffordSpinTopologicalSpace : TopologicalSpace Spin :=
  TopologicalSpace.induced (spinCoordinates m) inferInstance

private theorem continuous_spinCoordinates : Continuous (spinCoordinates m) := continuous_induced_dom

private theorem spinCoordinates_injective : Function.Injective (spinCoordinates m) := by
  intro s t h
  apply Subtype.ext
  apply Prod.ext
  · exact Units.ext (congrArg Prod.fst h)
  · apply LinearEquiv.toLinearMap_injective
    apply LinearMap.toMatrix'.injective
    exact congrArg (fun p : A × SO => p.2.val) h

instance realCliffordSpinT2 : T2Space Spin := (spinCoordinates_injective m).isEmbedding_induced.t2Space

/-- The spin projection is continuous in these coordinates. -/
theorem continuous_realCliffordSpinProjection : Continuous (realCliffordSpinProjection m) :=
  continuous_snd.comp (continuous_spinCoordinates m)

private theorem unitCoordinate_inv (s : Spin) : unitCoordinate m s⁻¹ = reverse (unitCoordinate m s) := by
  change (CliffordSpinLift.unit Q s⁻¹ : A) = reverse (CliffordSpinLift.unit Q s : A)
  rw [map_inv]
  apply (Units.mul_left_inj (CliffordSpinLift.unit Q s)).mp
  rw [Units.inv_mul]
  exact (CliffordSpinLift.reverse_mul_unit Q s).symm

private theorem continuous_reverse : Continuous (reverse : A →ₗ[ℝ] A) :=
  IsModuleTopology.continuous_of_linearMap reverse

private theorem realSO_topologicalGroup : IsTopologicalGroup SO := by
  let val : Matrix.SpecialLinearGroup (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ := Subtype.val
  have hv : IsInducing val := IsInducing.subtypeVal
  have he : IsInducing (val ∘ realSOInclusion m) := IsInducing.subtypeVal
  exact Topology.IsInducing.isTopologicalGroup (realSOInclusion m) (hv.of_comp_iff.mp he)

instance realCliffordSpinTopologicalGroup : IsTopologicalGroup Spin := by
  have := realSO_topologicalGroup m
  have hu : Continuous (unitCoordinate m) := continuous_fst.comp (continuous_spinCoordinates m)
  have hp := continuous_realCliffordSpinProjection m
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply continuous_induced_rng.mpr
    have h (x y : Spin) : spinCoordinates m (x * y) =
        (unitCoordinate m x * unitCoordinate m y, realCliffordSpinProjection m x * realCliffordSpinProjection m y) :=
      Prod.ext (congrArg Units.val (map_mul (CliffordSpinLift.unit Q) x y)) (map_mul _ _ _)
    simp only [Function.comp_def, h]
    exact ((hu.comp continuous_fst).mul (hu.comp continuous_snd)).prodMk
      ((hp.comp continuous_fst).mul (hp.comp continuous_snd))
  · apply continuous_induced_rng.mpr
    have h (x : Spin) : spinCoordinates m x⁻¹ =
        (reverse (unitCoordinate m x), (realCliffordSpinProjection m x)⁻¹) :=
      Prod.ext (unitCoordinate_inv m x) (map_inv _ _)
    simp only [Function.comp_def, h]
    exact ((continuous_reverse m).comp hu).prodMk hp.inv

private def spinEquations : Set (A × SO) :=
  { x | involute x.1 = x.1 ∧ reverse x.1 * x.1 = 1 ∧ x.1 * reverse x.1 = 1 ∧
    ∀ v : Fin m → ℝ, x.1 * ι Q v = ι Q (x.2.val.mulVec v) * x.1 }

private theorem range_spinCoordinates : range (spinCoordinates m) = spinEquations m := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨CliffordSpinLift.involute_unit Q s, CliffordSpinLift.reverse_mul_unit Q s, ?_, fun v => ?_⟩
    · change unitCoordinate m s * reverse (unitCoordinate m s) = 1
      rw [← unitCoordinate_inv]
      exact Units.mul_inv (CliffordSpinLift.unit Q s)
    · change unitCoordinate m s * ι Q v = ι Q ((realCliffordSpinProjection m s).val.mulVec v) * unitCoordinate m s
      rw [realCliffordSpinProjection_val, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      exact CliffordSpinLift.unit_mul_vector Q s v
  · rintro ⟨hi, hl, hr, hv⟩
    let a : Aˣ := ⟨x.1, reverse x.1, hr, hl⟩
    let e := (realSOIsometry m x.2).toLinearEquiv
    have hd : LinearEquiv.det e = 1 := by
      apply Units.ext
      rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', toMatrix_realSOIsometry]
      exact (Matrix.mem_specialOrthogonalGroup_iff.mp x.2.property).2
    have he (v : Fin m → ℝ) : e v = x.2.val.mulVec v := by
      rw [← Matrix.toLin'_apply, ← toMatrix_realSOIsometry m x.2, Matrix.toLin'_toMatrix']
      rfl
    let s : Spin := ⟨(a, e), hi, hl, hd, fun v => by rw [he]; exact hv v⟩
    exact ⟨s, Prod.ext rfl (Subtype.ext (toMatrix_realSOIsometry m x.2))⟩

private theorem isClosed_spinEquations : IsClosed (spinEquations m) := by
  have hi : Continuous (involute : A →ₐ[ℝ] A) :=
    IsModuleTopology.continuous_of_linearMap involute.toLinearMap
  have hι : Continuous (ι Q) := IsModuleTopology.continuous_of_linearMap (ι Q)
  have h₁ : IsClosed {x : A × SO | involute x.1 = x.1} :=
    isClosed_eq (hi.comp continuous_fst) continuous_fst
  have h₂ : IsClosed {x : A × SO | reverse x.1 * x.1 = 1} :=
    isClosed_eq (((continuous_reverse m).comp continuous_fst).mul continuous_fst) continuous_const
  have h₃ : IsClosed {x : A × SO | x.1 * reverse x.1 = 1} :=
    isClosed_eq (continuous_fst.mul ((continuous_reverse m).comp continuous_fst)) continuous_const
  have h₄ (v : Fin m → ℝ) :
      IsClosed {x : A × SO | x.1 * ι Q v = ι Q (x.2.val.mulVec v) * x.1} := by
    have hv := (continuous_subtype_val.comp continuous_snd : Continuous (fun x : A × SO => x.2.val)).matrix_mulVec
      (continuous_const (y := v))
    exact isClosed_eq (continuous_fst.mul continuous_const) ((hι.comp hv).mul continuous_fst)
  have hAll : IsClosed {x : A × SO | ∀ v : Fin m → ℝ, x.1 * ι Q v = ι Q (x.2.val.mulVec v) * x.1} := by
    convert isClosed_iInter h₄ using 1
    ext x
    simp
  exact h₁.inter (h₂.inter (h₃.inter hAll))

private theorem sum_sq_unitCoordinate (s : Spin) : ∑ t, (cliffordCoordinates m (unitCoordinate m s) t) ^ 2 = 1 := by
  have hp := cliffordScalarCoordinate_reverse_mul Q (Pi.basisFun ℝ (Fin m))
    (realSpinForm_basis_orthogonal m) (realSpinForm_basis m) (unitCoordinate m s) (unitCoordinate m s)
  change Langlands.QuadraticForm.cliffordScalarCoordinate Q (Pi.basisFun ℝ (Fin m))
    (reverse (unitCoordinate m s) * unitCoordinate m s) = _ at hp
  rw [show reverse (unitCoordinate m s) * unitCoordinate m s = 1 from CliffordSpinLift.reverse_mul_unit Q s,
    cliffordScalarCoordinate_one Q (Pi.basisFun ℝ (Fin m)) (realSpinForm_basis_orthogonal m)] at hp
  change (∑ t, ((spinBasis m).repr (unitCoordinate m s) t) ^ 2) = 1
  simpa only [spinBasis, pow_two] using hp.symm

private theorem compactSpace_realSO : CompactSpace SO := by
  apply isCompact_iff_compactSpace.mp
  have hc := _root_.Langlands.Archimedean.RealPrincipalSeriesDuality.isCompact_unitaryGroup_set m
  have hd : IsClosed {x : Matrix (Fin m) (Fin m) ℝ | x.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  exact hc.inter_right hd

/-- The Clifford spin group is compact. Its squared Clifford coordinates sum to one. -/
instance realCliffordSpinCompact : CompactSpace Spin := by
  have := compactSpace_realSO m
  let box : Set (Finset (Fin m) → ℝ) := {x | ∀ t, x t ∈ Icc (-1 : ℝ) 1}
  have hbox : IsCompact box := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hK : IsCompact (((cliffordCoordinates m).symm '' box) ×ˢ (univ : Set SO)) :=
    (hbox.image (cliffordCoordinates m).symm.continuous).prod isCompact_univ
  have hC : IsClosed (range (spinCoordinates m)) := range_spinCoordinates m ▸ isClosed_spinEquations m
  have hsubset : range (spinCoordinates m) ⊆ ((cliffordCoordinates m).symm '' box) ×ˢ (univ : Set SO) := by
    rintro _ ⟨s, rfl⟩
    refine ⟨⟨cliffordCoordinates m (unitCoordinate m s), ?_, (cliffordCoordinates m).symm_apply_apply _⟩, trivial⟩
    intro t
    have ht : (cliffordCoordinates m (unitCoordinate m s) t) ^ 2 ≤ 1 := by
      rw [← sum_sq_unitCoordinate m s]
      exact Finset.single_le_sum (fun u _ => sq_nonneg (cliffordCoordinates m (unitCoordinate m s) u)) (Finset.mem_univ t)
    exact ⟨by nlinarith, by nlinarith⟩
  apply isCompact_univ_iff.mp
  have he : IsEmbedding (spinCoordinates m) := (spinCoordinates_injective m).isEmbedding_induced
  rw [he.isInducing.isCompact_iff, image_univ]
  exact hK.of_isClosed_subset hC hsubset

/-- The compact spin projection is a covering homomorphism. -/
theorem realCliffordSpinProjection_isCoveringMap : IsCoveringMap (realCliffordSpinProjection m) := by
  have hcont := continuous_realCliffordSpinProjection m
  have hq := hcont.isClosedMap.isQuotientMap hcont (realCliffordSpinProjection_surjective m)
  have hfin : Set.Finite ((realCliffordSpinProjection m).ker : Set Spin) := by
    rw [← range_realCliffordSpinScalar, MonoidHom.coe_range]
    exact Set.finite_range _
  exact (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hfin.isDiscrete).isCoveringMap

end Langlands.KazhdanPatterson
