import Langlands.Global.GeneralLinearResidualDatumDiagonalCharacter
import Langlands.GroupScheme.Reductive.GeneralLinearWeyl

/-! # Root forms on real block determinant parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear GroupScheme.RealTorusSpace
open Langlands.GeneralLinear (BlockShape)

variable (F : Type) [Field F] {n : ℕ}
local notation "𝕜" => CommRingCat.of F
local notation "𝔻" => splitTorus.commGroupScheme (Spec 𝕜) (ULift (Fin n))
local notation "iD" => diagonalTorus (Fin n) 𝕜
local notation "cD" => characterCoordEquiv (Fin n) F
local notation "G" => groupScheme (Fin n) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin n) (R := 𝕜)

variable (Q : LinearMap.BilinForm ℝ (Vstar (splitTorus.commGroupScheme
  (Spec (CommRingCat.of F)) (ULift (Fin n)))))

/-- Half the squared length of a diagonal character for the chosen bilinear form. -/
def diagonalRootScale (β : characterLattice 𝔻) : ℝ :=
  Q ((1 : ℝ) ⊗ₜ[ℤ] β) ((1 : ℝ) ⊗ₜ[ℤ] β) / 2

variable {r s : Fin n} (hrs : r ≠ s)

include hrs in
private theorem permutationAction_swap (χ : characterLattice 𝔻) :
    permutationAction (Fin n) F (Equiv.swap r s) χ =
      χ - (cD χ r - cD χ s) • ((rootDatum (Fin n) F).root ⟨(r, s), hrs⟩) := by
  apply (cD).injective
  rw [map_sub, map_smul, characterCoordEquiv_rootDatum_root, sub_smul_rootCoord hrs]
  funext t
  rw [characterCoordEquiv_permutationAction, Equiv.swap_inv]
  rfl

include hrs in
theorem diagonalRootScale_pos (hQ : IsWeylInvariantInnerProduct iD Q) :
    0 < diagonalRootScale F Q ((rootDatum (Fin n) F).root ⟨(r, s), hrs⟩) := by
  apply half_pos
  apply hQ.2.1
  intro h
  have h' := congrArg (fun z => pair 𝔻 z ((1 : ℝ) ⊗ₜ[ℤ]
    cocharacterOfWeights F (Pi.single r 1))) h
  simp [pair_tmul_tmul, latticePairing_coord, characterCoordEquiv_rootDatum_root,
    rootCoord, Pi.single_apply, hrs] at h'

include hrs in
/-- Invariance under the transposition forces the root functional to be a scaled difference. -/
theorem diagonalForm_root (hQ : IsWeylInvariantInnerProduct iD Q)
    (χ : characterLattice 𝔻) :
    Q ((1 : ℝ) ⊗ₜ[ℤ] χ) ((1 : ℝ) ⊗ₜ[ℤ] ((rootDatum (Fin n) F).root ⟨(r, s), hrs⟩)) =
      ((cD χ r : ℝ) - (cD χ s : ℝ)) * diagonalRootScale F Q ((rootDatum (Fin n) F).root ⟨(r, s), hrs⟩) := by
  let w := Equiv.swap r s
  have hw := hQ.2.2 (QuotientGroup.mk (permNormalizer F w))
    ((1 : ℝ) ⊗ₜ[ℤ] χ) ((1 : ℝ) ⊗ₜ[ℤ] ((rootDatum (Fin n) F).root ⟨(r, s), hrs⟩))
  have hn : permutationAction (Fin n) F w ((rootDatum (Fin n) F).root ⟨(r, s), hrs⟩) = -((rootDatum (Fin n) F).root ⟨(r, s), hrs⟩) := by
    apply (cD).injective
    funext t
    rw [characterCoordEquiv_permutationAction, map_neg, characterCoordEquiv_rootDatum_root]
    simp [w, rootCoord, Pi.single_apply, Equiv.swap_apply_eq_iff]
  rw [relativeWeylFullRealAction_tmul, relativeWeylFullRealAction_tmul,
    relativeWeylLatticeAction_mk, weylAction_permNormalizer, hn, permutationAction_swap F hrs,
    tmul_sub, tmul_neg, tmul_smul, ← Int.cast_smul_eq_zsmul ℝ,
    map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, map_neg, map_neg] at hw
  rw [diagonalRootScale]
  push_cast at hw
  linear_combination -hw / 2

include hrs in
/-- For a real block parameter the coordinate difference is exactly the block gap. -/
theorem diagonalForm_blocks_root (hQ : IsWeylInvariantInnerProduct iD Q)
    (B : BlockShape n) (x : Fin B.length → ℝ) :
    Q (∑ j, x j ⊗ₜ[ℤ] diagonalBlockCharacter F B j) ((1 : ℝ) ⊗ₜ[ℤ] ((rootDatum (Fin n) F).root ⟨(r, s), hrs⟩)) =
      (x (B.coordinateBlock r) - x (B.coordinateBlock s)) * diagonalRootScale F Q ((rootDatum (Fin n) F).root ⟨(r, s), hrs⟩) := by
  have he (j : Fin B.length) : x j ⊗ₜ[ℤ] diagonalBlockCharacter F B j =
      x j • ((1 : ℝ) ⊗ₜ[ℤ] diagonalBlockCharacter F B j) := by rw [smul_tmul', smul_eq_mul, mul_one]
  simp only [he, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    diagonalForm_root F Q hrs hQ, characterCoordEquiv_diagonalBlockCharacter]
  simp [← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]

end Langlands.Global.GeneralLinearResidual
