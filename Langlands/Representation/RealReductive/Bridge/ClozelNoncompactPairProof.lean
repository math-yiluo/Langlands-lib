import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactPairStatement
import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryComplexLieAlgebra
import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryStructure

/-! # Identification of the Harish-Chandra pair for U(n−1,1) -/

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "R" => clozelNoncompactUnitary n
local notation "S" => (R).zeroReductive (clozelNoncompactUnitary_isInnerType n)
local notation "Q" => harrisUnitaryPair n Unit ()
local notation "A" => ClozelRealPlace.MatrixAlgebra n

private theorem clozelLieComparison (L : LieSubalgebra ℝ (A)) (h : L = (S).lieAlgebra) :
    ∃ eL : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Unit,
      (∀ (z : ℂ) (X : L), (eL (z ⊗ₜ[ℝ] X)).matrices = z • X.val) ∧
      (∀ X, X ∈ Submodule.span ℂ ((TensorProduct.mk ℝ ℂ L 1) ''
        {Y : L | (R).dagger Y.val = -Y.val}) ↔ eL X ∈ (Q).kAlgebra) := by
  subst L
  refine ⟨harrisZeroLieEquiv n, ?_, ?_⟩
  · intro z X
    rw [harrisZeroLieEquiv_apply, harrisZeroLieHom_matrices, complexifiedInclusionLinear_tmul]
  · intro X
    rw [harrisZeroLieEquiv_apply]
    have he := (harrisZeroLieHom_mem_compactLie_iff n X).symm
    rw [← LieSubalgebra.mem_toSubmodule, RealReductiveGroup.kAlgebra_toSubmodule_eq_span] at he
    exact he

/-- The compact group and Lie algebra isomorphisms respect the compact Lie
subalgebra and the adjoint actions. -/
theorem clozelNoncompactPair : ClozelNoncompactPairStatement := by
  intro n
  dsimp only
  let eK : (clozelNoncompactUnitary n).maximalCompact ≃* harrisUnitaryK n Unit () :=
    MulEquiv.subgroupCongr (clozelNoncompactUnitary_maximalCompact n)
  obtain ⟨eL, hL, hK⟩ := clozelLieComparison n (clozelNoncompactUnitary n).lieAlgebra
    ((clozelNoncompactUnitary n).zeroReductive_lieAlgebra_eq (clozelNoncompactUnitary_isInnerType n)
      (clozelNoncompactUnitary_zeroGroup n)).symm
  refine ⟨eK, eL, fun _ => rfl, hL, ?_, ?_⟩
  · intro X
    rw [← LieSubalgebra.mem_toSubmodule, RealReductiveGroup.kAlgebra_toSubmodule_eq_span]
    exact hK X
  intro k X
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => simp only [map_add, hX, hY]
  | tmul z X =>
    apply HarrisUnitaryLieAlgebra.ext
    change (eL ((clozelNoncompactUnitary n).pairAdjoint k (z ⊗ₜ[ℝ] X))).matrices =
      (harrisUnitaryAd n Unit () (eK k).val (eL (z ⊗ₜ[ℝ] X))).matrices
    rw [RealReductiveGroup.pairAdjoint_tmul, hL, matrices_harrisUnitaryAd, hL,
      mul_smul_comm, smul_mul_assoc]
    rfl

end Langlands.RealReductive.Bridge
