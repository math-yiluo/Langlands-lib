import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalFiberImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalLocalProjection

/-! # The diagonal action on separated tensors -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric LeviTensor Langlands.Automorphic
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open scoped TensorProduct
open private matrix_unit from Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCenterProjection
open private dir diag_unit traceTwist from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalTensorAction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
  (p q : Fin B.length)
  (E : ModuleRep.{0,0,0} (glReal (B.size p)).harishChandraPair)
  (H : ModuleRep.{0,0,0} (glReal (B.size q)).harishChandraPair)
  (F : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
  (k : E.Space ⊗[ℂ] H.Space →ₗ[ℂ] F.Space)
local notation "M" => blockRanks B Unit
local notation "A" => GLProd ℂ M
local notation "G" => realDiagonalTensorAction π s F p q
local notation "c" => realDiagonalAttach k (Block.KFinite (π p)) (Block.KFinite (π q))
local instance attachGroup : AddCommGroup ((↥(π p).KFinite ⊗[ℂ] ↥(π q).KFinite) ⊗[ℂ] F.Space) :=
  tensorGroup π F p q

/-- Read one component of the matrix product in real pair coordinates. -/
def realDiagonalComponent : A →ₗ⁅ℂ⁆ (glReal (B.size p)).complexLieAlgebra :=
  (realOrdinaryLieMatrix (B.size p)).symm.toLieHom.comp
    (Pi.evalAlgHom ℂ (fun a => Matrix (Fin (M a)) (Fin (M a)) ℂ) ((),p)).toLieHom

private theorem component_unit (a : Coord M) :
    realDiagonalComponent p (glBasis ℂ M a) = realBlockDirection (diagBlock B (dir a) p) := by
  apply (realOrdinaryLieMatrix (B.size p)).injective
  change (realOrdinaryLieMatrix (B.size p)) ((realOrdinaryLieMatrix (B.size p)).symm
    (glBasis ℂ M a ((),p))) = (realOrdinaryLieMatrix (B.size p)) _
  rw [LieEquiv.apply_symm_apply,diag_unit,realBlockDirection,realOrdinaryLieMatrix_tmul,one_smul]

private theorem diagonal_dir (a : Coord M) : realDiagonalPart B (dir a) = dir a := by
  ext i j
  simp only [realDiagonalPart,Matrix.of_apply,dir,Matrix.single_apply]
  split
  · rfl
  · rename_i h
    split
    · rename_i he
      exfalso
      apply h
      obtain ⟨rfl,rfl⟩ := he
      simp [blockCoord,coordinateBlock_index]
    · rfl

variable (hk : ∀ (a : Matrix (Fin N) (Fin N) ℝ) y,
  k (leviTensorSum (E.lieAction (realBlockDirection (diagBlock B a p)))
    (H.lieAction (realBlockDirection (diagBlock B a q))) y) =
      F.lieAction (realBlockDirection (realDiagonalPart B a)) (k y))

include hk in
theorem realDiagonalCoefficient_action (X : A) (y : E.Space ⊗[ℂ] H.Space) :
    k (leviTensorSum (E.lieAction (realDiagonalComponent p X))
      (H.lieAction (realDiagonalComponent q X)) y) =
    F.lieAction ((realOrdinaryLieProduct N).symm (blockMatrixInclusion B X)) (k y) := by
  let R := lieTensorRepresentation (E.lieAction.comp (realDiagonalComponent p))
    (H.lieAction.comp (realDiagonalComponent q))
  let S := F.lieAction.comp ((realOrdinaryLieProduct N).symm.toLieHom.comp
    (blockMatrixInclusion B (ι := Unit)).toLieHom)
  let g := k.comp ((LinearMap.applyₗ («R» := ℂ) y).comp R.toLinearMap)
  let h := (LinearMap.applyₗ («R» := ℂ) (k y)).comp S.toLinearMap
  suffices g = h from LinearMap.congr_fun this X
  apply (glBasis ℂ M).ext
  intro a
  change k (leviTensorSum (E.lieAction (realDiagonalComponent p (glBasis ℂ M a)))
      (H.lieAction (realDiagonalComponent q (glBasis ℂ M a))) y) =
    F.lieAction ((realOrdinaryLieProduct N).symm (blockMatrixInclusion B (glBasis ℂ M a))) (k y)
  rw [component_unit,component_unit,hk,diagonal_dir,blockMatrixInclusion_basis]
  exact congrArg (fun X => F.lieAction X (k y)) (matrix_unit _ _).symm

/-- The block Lie action on the tensor with its own coefficient. -/
def realDiagonalTranslatedAction := lieTensorRepresentation (realBlockPairModule (π p)).lieAction E.lieAction

private theorem attach_pure (v : (π p).KFinite) (w : (π q).KFinite) (e : E.Space) (h : H.Space) :
    c ((v ⊗ₜ[ℂ] e) ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] h)) = (v ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] k (e ⊗ₜ[ℂ] h) := by
  simp [realDiagonalAttach]

/-- The diagonal Lie action on the separated image is the two block actions plus the trace. -/
def RealDiagonalAttachActionStatement : Prop :=
  (∀ (a : Matrix (Fin N) (Fin N) ℝ) y,
    k (leviTensorSum (E.lieAction (realBlockDirection (diagBlock B a p)))
      (H.lieAction (realBlockDirection (diagBlock B a q))) y) =
        F.lieAction (realBlockDirection (realDiagonalPart B a)) (k y)) →
  ∀ (X : A) (a : ↥(π p).KFinite ⊗[ℂ] E.Space) (b : ↥(π q).KFinite ⊗[ℂ] H.Space),
    G X (c (a ⊗ₜ[ℂ] b)) = realDiagonalTrace s X • c (a ⊗ₜ[ℂ] b) +
      c ((realDiagonalTranslatedAction π p E (realDiagonalComponent p X) a) ⊗ₜ[ℂ] b) +
      c (a ⊗ₜ[ℂ] (realDiagonalTranslatedAction π q H (realDiagonalComponent q X) b))

theorem realDiagonalAttach_action : RealDiagonalAttachActionStatement π s p q E H F k := by
  intro h X a b
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => simp only [TensorProduct.add_tmul,map_add,smul_add,ha,ha']; abel
  | tmul v e =>
    induction b using TensorProduct.inductionOn with
    | add b b' hb hb' => simp only [TensorProduct.tmul_add,map_add,smul_add,hb,hb']; abel
    | tmul w u =>
      rw [attach_pure,realDiagonalTensorAction,lieTensorRepresentation_tmul]
      have hf := realDiagonalCoefficient_action p q E H F k h X (e ⊗ₜ[ℂ] u)
      change _ + (v ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] F.lieAction ((realOrdinaryLieProduct N).symm
        (blockMatrixInclusion B X)) (k (e ⊗ₜ[ℂ] u)) = _
      rw [← hf,leviTensorSum_tmul]
      have he (j : Fin B.length) : realDiagonalBlockAction π j X =
          (realBlockPairModule (π j)).lieAction (realDiagonalComponent j X) := rfl
      simp only [he,realDiagonalPairAction,traceTwist,LieHom.coe_mk,
        LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
        realDiagonalTranslatedAction,lieTensorRepresentation_tmul,TensorProduct.add_tmul,
        TensorProduct.tmul_add,TensorProduct.smul_tmul',map_add,attach_pure]
      abel

@[simp] theorem realDiagonalComponent_same (X : (glReal (B.size p)).complexLieAlgebra) :
    realDiagonalComponent p (realDiagonalBlockDirection B p X) = X := by
  change (realOrdinaryLieMatrix (B.size p)).symm
    (matrixFactorLieInclusion M ((),p) (realOrdinaryLieMatrix (B.size p) X) ((),p)) = X
  rw [matrixFactorLieInclusion_apply,Pi.single_eq_same,LieEquiv.symm_apply_apply]

theorem realDiagonalComponent_other (hne : q ≠ p) (X : (glReal (B.size p)).complexLieAlgebra) :
    realDiagonalComponent q (realDiagonalBlockDirection B p X) = 0 := by
  change (realOrdinaryLieMatrix (B.size q)).symm
    (matrixFactorLieInclusion M ((),p) (realOrdinaryLieMatrix (B.size p) X) ((),q)) = 0
  rw [matrixFactorLieInclusion_apply,Pi.single_eq_of_ne (by simp [hne]),map_zero]

theorem realDiagonalTrace_block (X : (glReal (B.size p)).complexLieAlgebra) :
    realDiagonalTrace s (realDiagonalBlockDirection B p X) = realDiagonalBlockScalar B s p X := by
  unfold realDiagonalTrace
  rw [Finset.sum_eq_single p]
  · change (matrixFactorLieInclusion M ((),p) (realOrdinaryLieMatrix (B.size p) X) ((),p)).trace * _ = _
    rw [matrixFactorLieInclusion_apply,Pi.single_eq_same]
    rfl
  · intro j _ hj
    change (matrixFactorLieInclusion M ((),p) (realOrdinaryLieMatrix (B.size p) X) ((),j)).trace * _ = _
    rw [matrixFactorLieInclusion_apply,Pi.single_eq_of_ne (by simp [hj]),Matrix.trace_zero,zero_mul]
  · simp

open UniversalEnvelopingAlgebra

include hk in
theorem realDiagonalAttach_center_left (hne : p ≠ q) (z : (glReal (B.size p)).envelopingCenter)
    (a : ↥(π p).KFinite ⊗[ℂ] E.Space) (b : ↥(π q).KFinite ⊗[ℂ] H.Space) :
    lift ℂ G (realDiagonalBlockCenter B s p z).val (c (a ⊗ₜ[ℂ] b)) =
      c (lift ℂ (realDiagonalTranslatedAction π p E) z.val a ⊗ₜ[ℂ] b) := by
  let f := (c).comp ((TensorProduct.mk ℂ _ _).flip b)
  refine realDiagonalBlockCenter_action B s p (realDiagonalTranslatedAction π p E) G f ?_ z a
  intro X v
  change G _ (c (v ⊗ₜ[ℂ] b)) = _
  rw [realDiagonalAttach_action π s p q E H F k hk,realDiagonalTrace_block,realDiagonalComponent_same,
    realDiagonalComponent_other p q hne.symm,map_zero,LinearMap.zero_apply,TensorProduct.tmul_zero,
    map_zero,add_zero]
  rfl

include hk in
theorem realDiagonalAttach_center_right (hne : p ≠ q) (z : (glReal (B.size q)).envelopingCenter)
    (a : ↥(π p).KFinite ⊗[ℂ] E.Space) (b : ↥(π q).KFinite ⊗[ℂ] H.Space) :
    lift ℂ G (realDiagonalBlockCenter B s q z).val (c (a ⊗ₜ[ℂ] b)) =
      c (a ⊗ₜ[ℂ] lift ℂ (realDiagonalTranslatedAction π q H) z.val b) := by
  let f := (c).comp (TensorProduct.mk ℂ _ _ a)
  refine realDiagonalBlockCenter_action B s q (realDiagonalTranslatedAction π q H) G f ?_ z b
  intro X v
  change G _ (c (a ⊗ₜ[ℂ] v)) = _
  rw [realDiagonalAttach_action π s p q E H F k hk,realDiagonalTrace_block,realDiagonalComponent_same,
    realDiagonalComponent_other q p hne,map_zero,LinearMap.zero_apply,TensorProduct.zero_tmul,
    map_zero,add_zero]
  rfl

#check RealDiagonalAttachActionStatement
end Langlands.NormalizedIntertwining.Archimedean
