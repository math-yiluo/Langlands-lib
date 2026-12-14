import Langlands.Shimura.PEL.HarrisAwayFrameRestriction
import Langlands.Shimura.PEL.ScalarExtensionTopology

/-! # Restricting an operator in an away frame to the prime Tate module -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.Shimura.PEL.KottwitzPointCount
open Global Global.PrimeToFiniteAdeleCoordinates Langlands.AbelianScheme
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule

variable {p : ℕ} {preservation : pullbackTensorComparisonIsIsoStatement.{0}}
  {composition : PullbackTensorCompositionStatement.{0}}
  {unitCoherence : PullbackTensorUnitCoherenceStatement.{0}}
  {associativity : ExplicitPullbackTensorAssociativityStatement.{0}}
  {comparison : TensorMonoidalLeftUnitorComparisonStatement.{0}}
  {symmetry : PullbackTensorSymmetryStatement.{0}}
  {stability : PicardZeroPullbackStatement.{0}}
  {S : Scheme.{0}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  {hA : HasDualScheme A} {geometryA : DualSchemeGeometry A hA}
  {MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA))}
  {evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA))}
  {compatibility : RelativeFiniteWeilTransitionStatement.{0}} {T : Over S}
  {lam : Hom0 A (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
    evaluationA stability composition unitCoherence associativity comparison symmetry)}
  {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {B : Type} [Ring B] [Algebra ℚ B] {i : B →ₐ[ℚ] Rationalization.End A}
  {ψ : LinearMap.BilinForm ℚ B} [Module.Finite ℚ B]
  (hp : p ≠ 0)
  (ξ : AwayWeilHom0Frame p hAway preservation composition unitCoherence
    associativity comparison symmetry stability hA geometryA MA evaluationA compatibility T lam
    B i B ψ) (v : PrimeToFinitePlace p)

local notation "ℓ" => (placePrime p v : ℕ)
local notation "L" => ℚ_[ℓ]
local notation "Af" => PrimeToFiniteAdeles p
local notation "pr" => GroupScheme.Tate.AwayPlace.tateEval A.toGrp T p v
local notation "E" => primeEquivOfAway hp ξ (Module.finBasis ℚ B) v

/-- The linear coordinates at a retained place of the away frame on a regular module. -/
def awayOperatorEquiv : (L ⊗[ℚ] B) ≃ₗ[L] Tate.PrimeAdic.Rational A T ℓ := by
  letI := scalarExtensionAlgebraModule B B L
  letI := primeTateAlgebraModule ℓ B A T i
  refine { (E).toAddEquiv with map_smul' := ?_ }
  intro c y
  change E (c • y) = c • E y
  have h := (E).map_smul ((1 : B) ⊗ₜ[ℚ] c) y
  rw [scalarExtensionAlgebraModule_one_tmul_smul] at h
  rw [h]
  change primeTateAlgebraAction ℓ B A T i ((1 : B) ⊗ₜ[ℚ] c) (E y) = c • E y
  rw [primeTateAlgebraAction_tmul,map_one]
  exact LinearMap.congr_fun (Tate.PrimeAdic.rationalHomMap_identity (A := A) T ℓ) (c • E y)

theorem awayOperatorEquiv_left (u : B) (y : L ⊗[ℚ] B) :
    Tate.PrimeAdic.rationalEndAction T ℓ A (i u) (awayOperatorEquiv hp ξ v y) =
      awayOperatorEquiv hp ξ v ((1 ⊗ₜ[ℚ] u) * y) := by
  let := scalarExtensionAlgebraModule B B L
  let := primeTateAlgebraModule ℓ B A T i
  have hmul : (u ⊗ₜ[ℚ] (1 : L)) • y = ((1 : L) ⊗ₜ[ℚ] u) * y := by
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add,mul_add,hx,hy]
    | tmul l b => rw [scalarExtensionAlgebraModule_tmul_smul,Algebra.TensorProduct.tmul_mul_tmul]; rfl
  change Tate.PrimeAdic.rationalEndAction T ℓ A (i u) (E y) = E _
  rw [← hmul,LinearEquiv.map_smul]
  change _ = primeTateAlgebraAction ℓ B A T i (u ⊗ₜ[ℚ] (1 : L)) (E y)
  rw [primeTateAlgebraAction_tmul,one_smul]; rfl

theorem awayOperatorEquiv_eval (z : Af ⊗[ℚ] B) :
    pr (ξ.1 z) = awayOperatorEquiv hp ξ v (AlgebraInvolution.changeCoefficients (padicEval p v) z) := by
  have he : padicEvalTensor p v z = AlgebraInvolution.changeCoefficients (padicEval p v) z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  rw [← he]
  exact tateEval_awayFrame_eq hp ξ (Module.finBasis ℚ B) v z

theorem awayOperatorEquiv_right (π : End0 A) (x : Af ⊗[ℚ] B)
    (hx : Tate.rationalHomMap T (fun m => m.Coprime p) π.asHom (ξ.1 1) = ξ.1 x) :
    Tate.PrimeAdic.rationalEndAction T ℓ A π (awayOperatorEquiv hp ξ v 1) =
      awayOperatorEquiv hp ξ v (AlgebraInvolution.changeCoefficients (padicEval p v) x) := by
  have hh := Tate.AwayPlace.tateEval_homMap T p π.asHom v (ξ.1 1)
  rw [hx,awayOperatorEquiv_eval hp,awayOperatorEquiv_eval hp,map_one] at hh
  exact hh.symm

theorem awayOperatorEquiv_right_place (π : End0 A) (x : Af ⊗[ℚ] B)
    (hx : Tate.rationalHomMap T (fun m => m.Coprime p) π.asHom (ξ.1 1) = ξ.1 x) :
    Tate.PrimeAdic.rationalEndAction T ℓ A π (awayOperatorEquiv hp ξ v 1) =
      awayOperatorEquiv hp ξ v (AlgebraInvolution.changeCoefficients (placeEquiv p v).toAlgHom
        (AlgebraInvolution.changeCoefficients (eval p v) x)) := by
  rw [awayOperatorEquiv_right hp ξ v π x hx]
  apply congrArg
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add y z hy hz => rw [map_add,map_add,map_add,hy,hz]

end Langlands.Shimura.PEL.KottwitzPointCount
