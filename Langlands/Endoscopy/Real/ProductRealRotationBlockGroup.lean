import Langlands.Endoscopy.Real.ProductRealRotationFibreWeil
import Langlands.Endoscopy.Real.RealTorusLiftProof

/-! # The standard coordinates of one orthogonal L-group over the real Weil group -/

noncomputable section
set_option autoImplicit false
open Matrix Langlands.QuadraticForm

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

open Weil.Archimedean RealWeil
open EvenOrthogonal (dual full standard Half Space pairing)

/-- Standard coordinates over the Weil group, including the zero-plane case. -/
structure BlockModel (ι G : Type*) [DecidableEq ι] [Fintype ι] [Group G] where
  proj : G →* RealWeil
  matrix : G →* PlaneMatrix ι
  mem (x : G) : matrix x ∈ axisFibre ι (proj x)
  lift (w : RealWeil) (A : PlaneMatrix ι) : A ∈ axisFibre ι w →
    ∃! x, proj x = w ∧ matrix x = A

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The empty block has trivial dual group. Its entire L-group is the Weil group. -/
noncomputable def emptyBlock (ι : Type*) [DecidableEq ι] [Fintype ι] [IsEmpty ι] :
    BlockModel ι RealWeil where
  proj := MonoidHom.id _
  matrix := 1
  mem w := by
    change (1 : PlaneMatrix ι) ∈ axisFibre ι w
    exact ⟨one_mem_matrixIsometries _,by simp⟩
  lift w A _ := ⟨w,⟨rfl,Subsingleton.elim _ _⟩,fun _ h => h.1⟩

variable {m : ℕ} (E : Half m ≃ ι)

/-- Place the standard hyperbolic pairs in the order of the selected block. -/
def blockCoordinates (E : Half m ≃ ι) : Space m ℂ ≃ₗ[ℂ] (ι × Bool → ℂ) :=
  ((torusPairs m).trans (LinearEquiv.funCongrLeft ℂ (ℂ × ℂ) E.symm)).trans (axisPairs ι).symm

omit [DecidableEq ι] [Fintype ι] in
theorem blockCoordinates_pair (v : Space m ℂ) (i : Half m) :
    axisPairs ι (blockCoordinates E v) (E i) = torusPairs m v i := by
  change torusPairs m v (E.symm (E i)) = _
  rw [Equiv.symm_apply_apply]

theorem blockCoordinates_form (v z : Space m ℂ) :
    (axisForm ι).toBilin' (blockCoordinates E v) (blockCoordinates E z) =
      pairing m (1 : ℂˣ) v z := by
  rw [Matrix.toBilin'_apply', dotProduct, Fintype.sum_prod_type, ← Equiv.sum_comp E]
  simp only [Fintype.sum_bool, axisForm_mulVec, oppositeAxis]
  change ∑ i, ((torusPairs m v (E.symm (E i))).2 * (torusPairs m z (E.symm (E i))).1 +
    (torusPairs m v (E.symm (E i))).1 * (torusPairs m z (E.symm (E i))).2) = _
  simp_rw [Equiv.symm_apply_apply, add_comm ((torusPairs m v _).2 * _) _]
  rw [Fintype.sum_option]
  simp only [pairing, torusPairs, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Units.val_one]
  ring

/-- The standard matrix of a full isometry in the ordered block. -/
def blockMatrix (E : Half m ≃ ι) : full m (1 : ℂˣ) →* PlaneMatrix ι :=
  LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp ((blockCoordinates E).conjRingEquiv.toMonoidHom.comp
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (full m (1 : ℂˣ)).subtype))

theorem blockMatrix_apply (g : full m (1 : ℂˣ)) (v : Space m ℂ) :
    blockMatrix E g *ᵥ blockCoordinates E v = blockCoordinates E (g.val v) := by
  change LinearMap.toMatrix' ((blockCoordinates E).toLinearMap ∘ₗ g.val.toLinearMap ∘ₗ
    (blockCoordinates E).symm.toLinearMap) *ᵥ _ = _
  rw [LinearMap.toMatrix'_mulVec]
  change blockCoordinates E (g.val ((blockCoordinates E).symm (blockCoordinates E v))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem det_blockMatrix (g : full m (1 : ℂˣ)) :
    (blockMatrix E g).det = (EvenOrthogonal.det m (1 : ℂˣ) g : ℂ) := by
  change (LinearMap.toMatrix' ((blockCoordinates E).toLinearMap ∘ₗ g.val.toLinearMap ∘ₗ
    (blockCoordinates E).symm.toLinearMap)).det = (LinearEquiv.det g.val).val
  rw [LinearMap.det_toMatrix', LinearEquiv.coe_det, LinearMap.det_conj]

private theorem block_preserves (A : PlaneMatrix ι) : A ∈ matrixIsometries (axisForm ι) ↔
    ∀ v z, (axisForm ι).toBilin' (A *ᵥ blockCoordinates E v) (A *ᵥ blockCoordinates E z) =
      pairing m (1 : ℂˣ) v z := by
  have h : A ∈ matrixIsometries (axisForm ι) ↔
      (axisForm ι).toBilin'.comp A.toLin' A.toLin' = (axisForm ι).toBilin' := by
    rw [Matrix.toBilin'_comp, Matrix.toBilin'.injective.eq_iff]
    rfl
  rw [h, LinearMap.ext_iff]
  simp only [LinearMap.ext_iff, (blockCoordinates E).surjective.forall, ← blockCoordinates_form E]
  rfl

private theorem blockMatrix_exists {A : PlaneMatrix ι} (ha : A ∈ matrixIsometries (axisForm ι))
    (hd : A.det ≠ 0) : ∃! g, blockMatrix E g = A := by
  have hi : Function.Injective A.toLin' := Matrix.mulVec_injective_of_det_ne_zero hd
  let F := LinearEquiv.ofBijective A.toLin' ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let g := ((blockCoordinates E).trans F).trans (blockCoordinates E).symm
  have hg (v) : blockCoordinates E (g v) = A *ᵥ blockCoordinates E v :=
    (blockCoordinates E).apply_symm_apply _
  have his : g ∈ full m (1 : ℂˣ) := by
    intro v z
    change pairing m (1 : ℂˣ) (g v) (g z) = pairing m (1 : ℂˣ) v z
    rw [← blockCoordinates_form E, hg, hg]
    exact (block_preserves E A).mp ha v z
  refine ⟨⟨g,his⟩,Matrix.mulVec_injective ?_,fun h hh => Subtype.ext (LinearEquiv.ext fun v => ?_)⟩
  · funext x
    obtain ⟨v,rfl⟩ := (blockCoordinates E).surjective x
    rw [blockMatrix_apply]
    exact hg v
  · apply (blockCoordinates E).injective
    rw [← blockMatrix_apply, hh]
    exact (hg v).symm

variable {χ : RealWeil →* ℤˣ} (hj : χ j = (-1 : ℤˣ) ^ (m + 1))

omit [DecidableEq ι] in
include E hj in
private theorem determinant_character (w : RealWeil) :
    ((χ w : ℤ) : ℂ) = (realMark ((-1 : ℤˣ) ^ Fintype.card ι) w : ℂ) := by
  have ht (z : ComplexWeil) : χ (ofComplex z) = 1 := by
    obtain ⟨y, hy⟩ := IsAlgClosed.isSquare (z : ℂ)
    have hy0 : y ≠ 0 := fun h => z.ne_zero (hy.trans (by simp [h]))
    let t := Units.mk0 y hy0
    rw [show z = t * t from Units.ext hy, map_mul, map_mul, Int.units_mul_self]
  have hc : Fintype.card ι = m + 1 := by
    rw [← Fintype.card_congr E]
    change Fintype.card (Option (Fin m)) = _
    rw [Fintype.card_option, Fintype.card_fin]
  change _ = (RealLine.sign _ w : ℂ)
  rcases cases_complex_j w with h|h
  · rw [h, ht, RealLine.sign_apply, show (ofComplex w.complexPart).parity = false from rfl]
    simp
  · rw [h, map_mul, ht, one_mul, hj, RealLine.sign_apply,
      show (ofComplex w.complexPart * j).parity = true from rfl, hc]
    simp

local notation "L" => dual m ⋊[EvenOrthogonal.twist m χ] RealWeil

include hj in
private theorem block_mem (x : L) : blockMatrix E (standard m χ x) ∈ axisFibre ι x.right := by
  refine ⟨(block_preserves E _).mpr ?_,?_⟩
  · intro v z
    rw [blockMatrix_apply, blockMatrix_apply, blockCoordinates_form]
    exact (standard m χ x).property v z
  · rw [det_blockMatrix, ← determinant_character E hj]
    exact EvenOrthogonal.det_assemble (m := m) (d := (1 : ℂˣ)) ⟨x.left, χ x.right⟩

include hj in
private theorem block_lift (w : RealWeil) (A : PlaneMatrix ι) (ha : A ∈ axisFibre ι w) :
    ∃! x : L, x.right = w ∧ blockMatrix E (standard m χ x) = A := by
  obtain ⟨g,hg,hu⟩ := blockMatrix_exists E ha.1 (ha.2.symm ▸ (Units.ne_zero _))
  have hd := ha.2
  rw [← hg, det_blockMatrix, ← determinant_character E hj] at hd
  obtain ⟨z,hz⟩ := (EvenOrthogonal.assemble_bijective m (1 : ℂˣ)).surjective g
  have hr : z.right = χ w := by
    apply Units.ext
    apply Int.cast_injective (α := ℂ)
    rw [← EvenOrthogonal.det_assemble, hz]
    exact hd
  have hs : standard m χ ⟨z.left,w⟩ = g := by
    change EvenOrthogonal.assemble m (1 : ℂˣ) ⟨z.left,χ w⟩ = g
    rw [← hr]
    exact hz
  refine ⟨⟨z.left,w⟩,⟨rfl,by rw [hs,hg]⟩,?_⟩
  rintro x ⟨hw,hx⟩
  have he := (hu _ hx).trans hs.symm
  apply SemidirectProduct.ext _ hw
  apply Subtype.ext
  change x.left.val * EvenOrthogonal.component m (1 : ℂˣ) (χ x.right) =
    z.left.val * EvenOrthogonal.component m (1 : ℂˣ) (χ w) at he
  rw [hw] at he
  exact mul_right_cancel he

/-- The even orthogonal L-group with the discriminant permitting discrete series,
in the specified ordering of its hyperbolic planes. -/
noncomputable def orthogonalBlock (E : Half m ≃ ι) (hj : χ j = (-1 : ℤˣ) ^ (m + 1)) :
    BlockModel ι (dual m ⋊[EvenOrthogonal.twist m χ] RealWeil) where
  proj := SemidirectProduct.rightHom
  matrix := (blockMatrix E).comp (standard m χ)
  mem := block_mem E hj
  lift := block_lift E hj

namespace BlockModel

variable {G : Type*} [Group G] (M : BlockModel ι G) (b : ι → CircleCocycle)

theorem ext_element {x y : G} (hw : M.proj x = M.proj y) (ha : M.matrix x = M.matrix y) :
    x = y :=
  (M.lift _ _ (M.mem y)).unique ⟨hw,ha⟩ ⟨rfl,rfl⟩

private theorem exists_parameter (w : RealWeil) :
    ∃ x, M.proj x = w ∧ M.matrix x = weilAction b w :=
  (M.lift w _ (weilAction_mem_axisFibre b w)).exists

/-- Lift the normalized plane action to a section of the block projection. -/
noncomputable def parameter : RealWeil →* G :=
  MonoidHom.mk' (fun w => (M.exists_parameter b w).choose) (by
    intro w v
    apply M.ext_element
    · rw [map_mul M.proj, (M.exists_parameter b (w*v)).choose_spec.1,
        (M.exists_parameter b w).choose_spec.1, (M.exists_parameter b v).choose_spec.1]
    · rw [map_mul M.matrix, (M.exists_parameter b (w*v)).choose_spec.2,
        (M.exists_parameter b w).choose_spec.2, (M.exists_parameter b v).choose_spec.2, map_mul])

theorem parameter_proj (w : RealWeil) : M.proj (M.parameter b w) = w :=
  (M.exists_parameter b w).choose_spec.1

theorem parameter_matrix (w : RealWeil) : M.matrix (M.parameter b w) = weilAction b w :=
  (M.exists_parameter b w).choose_spec.2

theorem continuous_parameter_matrix : Continuous (fun w => M.matrix (M.parameter b w)) := by
  simp_rw [parameter_matrix]
  exact continuous_weilAction b

end BlockModel

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
