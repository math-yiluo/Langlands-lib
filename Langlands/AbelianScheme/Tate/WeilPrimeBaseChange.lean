import Langlands.AbelianScheme.Tate.WeilAlongHomBaseChange
import Langlands.AbelianScheme.Tate.WeilRationalPrimeAlongHom
import Langlands.AbelianScheme.Tate.WeilPrimeAwaySplit
import Langlands.AbelianScheme.Tate.PrimeBaseChange

/-! # Ground base change of the prime-adic Weil pairing -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme

variable {S S' : Scheme.{u}} (b : S' ⟶ S) (A : AbelianScheme S)

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  (universality : PicardZeroUniversalBaseChangeStatement.{u})
  (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (hA' : HasDualScheme ((baseChange b).obj A))
  (geometryA' : DualSchemeGeometry ((baseChange b).obj A) hA')
  (MA' : LineBundle ((relativeSpace ((baseChange b).obj A).X.hom).obj
    (dualScheme ((baseChange b).obj A) hA')))
  (evaluationA' : tensorObj (poincareFamily ((baseChange b).obj A) hA').obj.carrier
    MA'.obj ≅ structureSheaf ((relativeSpace ((baseChange b).obj A).X.hom).obj
      (dualScheme ((baseChange b).obj A) hA')))

local notation "GA" => dualCommGroupSchemeFromEvaluation A hA preservation MA evaluationA
  stability composition unitCoherence associativity comparison symmetry
set_option quotPrecheck false in
local notation "GAb" => dualCommGroupSchemeFromEvaluation ((baseChange b).obj A) hA'
  preservation MA' evaluationA' stability composition unitCoherence associativity comparison
  symmetry
local notation "GD" => Langlands.CommGroupScheme.toGrp GA
local notation "GDb" => Langlands.CommGroupScheme.toGrp GAb
local notation "dualLevel" => dualLevelBaseChange b A preservation composition unitCoherence
  associativity comparison symmetry stability universality hA MA evaluationA hA' MA' evaluationA'

variable (T : Over S') (p : ℕ) [Fact p.Prime]

/-- Coordinatewise base change on the prime-adic integral Tate module of the dual, built
from the canonical dual torsion comparison at every power of `p`. -/
def dualPrimeIntegralBaseChange :
    GroupScheme.Tate.PrimeAdic.Integral GDb T p ≃ₗ[ℤ_[p]]
      GroupScheme.Tate.PrimeAdic.Integral GD ((Over.map b).obj T) p where
  toFun y := ⟨fun n => dualLevel T (p ^ n) (y.val n), by
    intro n
    rw [← dualLevelBaseChange_transition, y.property n]⟩
  invFun y := ⟨fun n => (dualLevel T (p ^ n)).symm (y.val n), by
    intro n
    rw [← dualLevelBaseChange_symm_transition, y.property n]⟩
  left_inv y := by
    apply Subtype.ext
    funext n
    exact (dualLevel T (p ^ n)).symm_apply_apply (y.val n)
  right_inv y := by
    apply Subtype.ext
    funext n
    exact (dualLevel T (p ^ n)).apply_symm_apply (y.val n)
  map_add' y z := by
    apply Subtype.ext
    funext n
    exact (dualLevel T (p ^ n)).map_add (y.val n) (z.val n)
  map_smul' a y := by
    apply Subtype.ext
    funext n
    exact ZMod.map_smul (dualLevel T (p ^ n)).toAddMonoidHom
      (PadicInt.toZModPow n a) (y.val n)

local notation "dualPrime" => dualPrimeIntegralBaseChange b A preservation composition
  unitCoherence associativity comparison symmetry stability universality hA MA evaluationA
  hA' MA' evaluationA'

@[simp] theorem evaluation_dualPrimeIntegralBaseChange (n : ℕ)
    (y : GroupScheme.Tate.PrimeAdic.Integral GDb T p) :
    GroupScheme.Tate.PrimeAdic.evaluation GD ((Over.map b).obj T) p n (dualPrime T p y) =
      dualLevel T (p ^ n) (GroupScheme.Tate.PrimeAdic.evaluation GDb T p n y) := rfl

/-- Scalar extension to `ℚ_[p]` of the prime-adic dual comparison. -/
def dualPrimeRationalBaseChange :
    GroupScheme.Tate.PrimeAdic.Rational GDb T p ≃ₗ[ℚ_[p]]
      GroupScheme.Tate.PrimeAdic.Rational GD ((Over.map b).obj T) p :=
  (dualPrime T p).baseChange ℤ_[p] ℚ_[p] _ _

local notation "dualPrimeRational" => dualPrimeRationalBaseChange b A preservation composition
  unitCoherence associativity comparison symmetry stability universality hA MA evaluationA
  hA' MA' evaluationA'

@[simp] theorem dualPrimeRationalBaseChange_tmul (q : ℚ_[p])
    (y : GroupScheme.Tate.PrimeAdic.Integral GDb T p) :
    dualPrimeRational T p (q ⊗ₜ[ℤ_[p]] y) = q ⊗ₜ[ℤ_[p]] dualPrime T p y := rfl

local notation "DA" => dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
  evaluationA stability composition unitCoherence associativity comparison symmetry
local notation "lamBC" => canonicalDualValuedBaseChange b A preservation composition
  unitCoherence associativity comparison symmetry stability universality hA geometryA MA
  evaluationA hA' geometryA' MA' evaluationA'

/-- The prime-adic integral Tate map of the base-changed dual-valued homomorphism matches
the map of the original homomorphism under the two comparisons. -/
theorem dualPrimeIntegralBaseChange_canonicalDualValuedBaseChange (lam : A ⟶ DA)
    (y : GroupScheme.Tate.PrimeAdic.Integral ((baseChange b).obj A).toGrp T p) :
    dualPrime T p (GroupScheme.Tate.PrimeAdic.map T p (groupHom (lamBC lam)) y) =
      GroupScheme.Tate.PrimeAdic.map ((Over.map b).obj T) p (groupHom lam)
        (GroupScheme.Tate.PrimeAdic.integralBaseChange b A.toGrp T p y) := by
  apply Subtype.ext
  funext n
  exact dualLevelBaseChange_canonicalDualValuedBaseChange b A preservation composition
    unitCoherence associativity comparison symmetry stability universality hA geometryA MA
    evaluationA hA' geometryA' MA' evaluationA' T lam (p ^ n) (y.val n)

/-- The rational form of the previous square. -/
theorem dualPrimeRationalBaseChange_canonicalDualValuedBaseChange (lam : A ⟶ DA)
    (y : GroupScheme.Tate.PrimeAdic.Rational ((baseChange b).obj A).toGrp T p) :
    dualPrimeRational T p (GroupScheme.Tate.PrimeAdic.rationalMap T p (groupHom (lamBC lam)) y) =
      GroupScheme.Tate.PrimeAdic.rationalMap ((Over.map b).obj T) p (groupHom lam)
        (GroupScheme.Tate.PrimeAdic.rationalBaseChange b A.toGrp T p y) := by
  induction y using TensorProduct.inductionOn with
  | tmul q y =>
    rw [GroupScheme.Tate.PrimeAdic.rationalMap_tmul, dualPrimeRationalBaseChange_tmul,
      GroupScheme.Tate.PrimeAdic.rationalBaseChange_tmul,
      GroupScheme.Tate.PrimeAdic.rationalMap_tmul,
      dualPrimeIntegralBaseChange_canonicalDualValuedBaseChange]
  | add y z hy hz => simp only [map_add, hy, hz]

variable [QuasiSeparatedSpace S] [QuasiSeparatedSpace S']
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})

/-- Base change preserves the integral prime-adic Weil value, in the same twist of the
global sections of the test scheme. -/
theorem primeWeilValue_baseChange
    (x : GroupScheme.Tate.PrimeAdic.Integral ((baseChange b).obj A).toGrp T p)
    (y : GroupScheme.Tate.PrimeAdic.Integral GDb T p) :
    primeWeilValue preservation composition unitCoherence associativity comparison symmetry
        stability hA' MA' evaluationA' compatibility T p x y =
      primeWeilValue preservation composition unitCoherence associativity comparison symmetry
        stability hA MA evaluationA compatibility ((Over.map b).obj T) p
        (GroupScheme.Tate.PrimeAdic.integralBaseChange b A.toGrp T p x) (dualPrime T p y) := by
  apply Subtype.ext
  funext n
  exact finiteWeilLevelBilinearMap_baseChange b A preservation composition unitCoherence
    associativity comparison symmetry stability universality hA MA evaluationA hA' MA'
    evaluationA' (p ^ n) T (x.val n) (y.val n)

/-- Base change preserves the rational prime-adic Weil pairing. -/
theorem primeRationalWeilBilinearMap_baseChange
    (x : GroupScheme.Tate.PrimeAdic.Rational ((baseChange b).obj A).toGrp T p)
    (y : GroupScheme.Tate.PrimeAdic.Rational GDb T p) :
    primeRationalWeilBilinearMap preservation composition unitCoherence associativity
        comparison symmetry stability hA' MA' evaluationA' compatibility T p x y =
      primeRationalWeilBilinearMap preservation composition unitCoherence associativity
        comparison symmetry stability hA MA evaluationA compatibility ((Over.map b).obj T) p
        (GroupScheme.Tate.PrimeAdic.rationalBaseChange b A.toGrp T p x)
        (dualPrimeRational T p y) := by
  induction x using TensorProduct.inductionOn with
  | tmul q x =>
    induction y using TensorProduct.inductionOn with
    | tmul r y =>
      rw [GroupScheme.Tate.PrimeAdic.rationalBaseChange_tmul, dualPrimeRationalBaseChange_tmul,
        primeRationalWeilBilinearMap_tmul, primeRationalWeilBilinearMap_tmul]
      exact congrArg (fun w => (q * r) ⊗ₜ[ℤ_[p]] w)
        (primeWeilValue_baseChange b A preservation composition unitCoherence associativity
          comparison symmetry stability universality hA MA evaluationA hA' MA' evaluationA'
          T p compatibility x y)
    | add y z hy hz =>
      simp only [map_add, hy, hz]
  | add x z hx hz =>
    simp only [map_add, LinearMap.add_apply, hx, hz]

/-- Base change preserves the rational prime-adic Weil pairing pulled back in the second
variable along an actual dual-valued homomorphism. -/
theorem primeRationalWeilAlongHomBilinearMap_baseChange (lam : A ⟶ DA)
    (x y : GroupScheme.Tate.PrimeAdic.Rational ((baseChange b).obj A).toGrp T p) :
    primeRationalWeilAlongHomBilinearMap preservation composition unitCoherence associativity
        comparison symmetry stability hA' geometryA' MA' evaluationA' compatibility T p
        (lamBC lam) x y =
      primeRationalWeilAlongHomBilinearMap preservation composition unitCoherence associativity
        comparison symmetry stability hA geometryA MA evaluationA compatibility
        ((Over.map b).obj T) p lam
        (GroupScheme.Tate.PrimeAdic.rationalBaseChange b A.toGrp T p x)
        (GroupScheme.Tate.PrimeAdic.rationalBaseChange b A.toGrp T p y) := by
  simp only [primeRationalWeilAlongHomBilinearMap_apply]
  rw [primeRationalWeilBilinearMap_baseChange b A preservation composition unitCoherence
    associativity comparison symmetry stability universality hA MA evaluationA hA' MA'
    evaluationA']
  rw [dualPrimeRationalBaseChange_canonicalDualValuedBaseChange]

/-- The same identity for the pairing along the rationalized homomorphism. -/
theorem primeRationalWeilAlongHom0BilinearMap_baseChange_ofHom (lam : A ⟶ DA)
    (x y : Tate.PrimeAdic.Rational ((baseChange b).obj A) T p) :
    primeRationalWeilAlongHom0BilinearMap preservation composition unitCoherence associativity
        comparison symmetry stability hA' geometryA' MA' evaluationA' compatibility T p
        (Rationalization.ofHom (lamBC lam)) x y =
      primeRationalWeilAlongHom0BilinearMap preservation composition unitCoherence associativity
        comparison symmetry stability hA geometryA MA evaluationA compatibility
        ((Over.map b).obj T) p (Rationalization.ofHom lam)
        (Tate.PrimeAdic.rationalBaseChange b A T p x)
        (Tate.PrimeAdic.rationalBaseChange b A T p y) := by
  rw [primeRationalWeilAlongHom0BilinearMap_ofHom, primeRationalWeilAlongHom0BilinearMap_ofHom]
  exact primeRationalWeilAlongHomBilinearMap_baseChange b A preservation composition
    unitCoherence associativity comparison symmetry stability universality hA geometryA MA
    evaluationA hA' geometryA' MA' evaluationA' T p compatibility lam x y

end Langlands.AbelianScheme
