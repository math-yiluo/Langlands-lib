import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalShiftReduction
import Langlands.Representation.Archimedean.RelativeLieCohomology

/-! # The twisted Levi tensor in ordinary matrix coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric LeviTensor Langlands.Automorphic
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open scoped TensorProduct
open private matrix_unit from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCenterProjection
open private pair_derivative traceShift from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedBlockTranslation
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
  (F : ModuleRep.{0,0,0} (glReal N).harishChandraPair) (p q : Fin B.length)
local notation "A" => GLProd ℂ (blockRanks B Unit)

/-- The trace twist including the half modulus. -/
def realDiagonalTrace (X : GLProd ℂ (blockRanks B Unit)) : ℂ :=
  ∑ j, (X ((),j)).trace * (s j + (blockHalfExponent B.size j : ℂ))

private def traceTwist {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : A →ₗ⁅ℂ⁆ Module.End ℂ W) : A →ₗ⁅ℂ⁆ Module.End ℂ W where
  toFun X := realDiagonalTrace s X • LinearMap.id + ρ X
  map_add' X Y := by
    simp only [realDiagonalTrace,Pi.add_apply,Matrix.trace_add,add_mul,Finset.sum_add_distrib,
      add_smul,map_add]
    abel
  map_smul' z X := by
    simp only [realDiagonalTrace,Pi.smul_apply,Matrix.trace_smul,smul_mul_assoc,← Finset.smul_sum,
      smul_assoc,map_smul,smul_add,RingHom.id_apply]
  map_lie' {X Y} := by
    have hz : realDiagonalTrace s ⁅X,Y⁆ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [LieRing.of_associative_ring_bracket, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply,
        Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, zero_mul]
    rw [hz, zero_smul, zero_add, LieHom.map_lie]
    ext w
    simp only [LieRing.of_associative_ring_bracket,LinearMap.sub_apply,Module.End.mul_apply,
      LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul,smul_add]
    rw [smul_comm (realDiagonalTrace s Y) (realDiagonalTrace s X)]
    abel

/-- The differentiated representation of one Levi block in ordinary coordinates. -/
def realDiagonalBlockAction : A →ₗ⁅ℂ⁆ Module.End ℂ ↥(π p).KFinite :=
  ((realBlockPairModule (π p)).lieAction.comp (realOrdinaryLieMatrix (B.size p)).symm.toLieHom).comp
    (Pi.evalAlgHom ℂ (fun a => Matrix (Fin (blockRanks B Unit a)) (Fin (blockRanks B Unit a)) ℂ)
      ((),p)).toLieHom

/-- The normalized pair action before including the finite coefficient. -/
def realDiagonalPairAction :=
  traceTwist s (lieTensorRepresentation (realDiagonalBlockAction π p) (realDiagonalBlockAction π q))

/-- The normalized pair tensored with the restriction of the ambient representation. -/
def realDiagonalTensorAction :=
  lieTensorRepresentation (V := (↥(π p).KFinite ⊗[ℂ] ↥(π q).KFinite)) (realDiagonalPairAction π s p q)
    (F.lieAction.comp ((realOrdinaryLieProduct N).symm.toLieHom.comp
      (blockMatrixInclusion B (ι := Unit)).toLieHom))

private def dir (a : Coord (blockRanks B Unit)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.single (blockCoord B a).2.1 (blockCoord B a).2.2 1

private theorem diag_unit (a : Coord (blockRanks B Unit)) :
    glBasis ℂ (blockRanks B Unit) a ((),p) = (diagBlock B (dir a) p).map Complex.ofReal := by
  ext i j
  rw [← blockMatrixInclusion_apply_index B (glBasis ℂ (blockRanks B Unit) a) () p i j,blockMatrixInclusion_basis,glBasis_apply]
  change (unit ℂ (fun _ : Unit => N) () (blockCoord B a).2.1 (blockCoord B a).2.2) () _ _ = _
  simp [unit,dir,diagBlock, Matrix.single_apply,apply_ite Complex.ofReal]

private theorem action_unit (a : Coord (blockRanks B Unit)) :
    realDiagonalBlockAction π p (glBasis ℂ (blockRanks B Unit) a) =
      (π p).gkLie (1 ⊗ₜ[ℝ] diagBlock B (dir a) p) := by
  change (realBlockPairModule (π p)).lieAction ((realOrdinaryLieMatrix (B.size p)).symm
    (glBasis ℂ (blockRanks B Unit) a ((),p))) =
      (realBlockPairModule (π p)).lieAction (realBlockDirection _)
  congr 1
  apply (realOrdinaryLieMatrix (B.size p)).injective
  change (realOrdinaryLieMatrix (B.size p)) ((realOrdinaryLieMatrix (B.size p)).symm
    (glBasis ℂ (blockRanks B Unit) a ((),p))) = (realOrdinaryLieMatrix (B.size p))
    (realBlockDirection (diagBlock B (dir a) p))
  rw [LieEquiv.apply_symm_apply,diag_unit,realBlockDirection,realOrdinaryLieMatrix_tmul,one_smul]

private theorem trace_unit (a : Coord (blockRanks B Unit)) :
    realDiagonalTrace s (glBasis ℂ (blockRanks B Unit) a) = traceShift (B := B) s (dir a) := by
  unfold realDiagonalTrace traceShift
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_unit]
  simp [Matrix.trace]

variable (hpq : p ≠ q) (hc : ∀ j, j = p ∨ j = q)

/-- The diagonal model separates the two inducing factors. -/
def realDiagonalTensorEquiv :=
  TensorProduct.congr (realLeviPairEquiv π hpq hc) (LinearEquiv.refl ℂ F.Space)

local instance tensorGroup : AddCommGroup ((↥(π p).KFinite ⊗[ℂ] ↥(π q).KFinite) ⊗[ℂ] F.Space) :=
  @TensorProduct.addCommGroup ℂ _ (↥(π p).KFinite ⊗[ℂ] ↥(π q).KFinite) F.Space _ _ _ _

/-- The twisted tensor realizes the normalized diagonal action on the coefficients. -/
def RealDiagonalTensorActionStatement : Prop :=
  RealInducedDiagonalAction π s F (W := ((↥(π p).KFinite ⊗[ℂ] ↥(π q).KFinite) ⊗[ℂ] F.Space))
    (realDiagonalTensorAction π s F p q)
    (realDiagonalTensorEquiv π F p q hpq hc).toLinearMap

theorem realDiagonalTensorAction_spec : RealDiagonalTensorActionStatement π s F p q hpq hc := by
  intro a y
  have hpair (x : kFiniteLeviProduct π) :
      realLeviPairEquiv π hpq hc (realLeviDerivative π s (dir a) x) =
        realDiagonalPairAction π s p q (glBasis ℂ (blockRanks B Unit) a) (realLeviPairEquiv π hpq hc x) := by
    rw [pair_derivative π s hpq hc, ← trace_unit, ← action_unit, ← action_unit]
    rfl
  have hfin : (realOrdinaryLieProduct N).symm
      (blockMatrixInclusion B (glBasis ℂ (blockRanks B Unit) a)) = realBlockDirection (dir a) := by
    rw [blockMatrixInclusion_basis]
    exact matrix_unit _ _
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  | tmul x u =>
    change realDiagonalTensorEquiv π F p q hpq hc (realTensorCoefficientDerivative π s F (dir a) (x ⊗ₜ[ℂ] u)) = _
    rw [realTensorCoefficientDerivative, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, map_add]
    simp only [realDiagonalTensorEquiv, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearEquiv.coe_coe, realDiagonalTensorAction, lieTensorRepresentation_tmul, hpair]
    change _ = _ + realLeviPairEquiv π hpq hc x ⊗ₜ[ℂ] F.lieAction ((realOrdinaryLieProduct N).symm
      (blockMatrixInclusion B (glBasis ℂ (blockRanks B Unit) a))) u
    rw [hfin]

#check RealDiagonalTensorActionStatement
end Langlands.NormalizedIntertwining.Archimedean
