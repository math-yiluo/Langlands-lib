import Langlands.AbelianScheme.ComplexRiemannStatement
import Langlands.AbelianScheme.Tate.WeilIntegral
import Langlands.AlgebraicGeometry.Picard.RelativePolarization
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Complex Riemann forms and the actual finite Weil pairings -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (A : AbelianScheme ComplexBase) (u : ComplexExponential A)
  (hA : HasDualScheme A) (geometry : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluation : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))

local notation "DA" => dualAbelianSchemeFromEvaluation A hA geometry preservation MA
  evaluation stability composition unitCoherence associativity comparison symmetry
local notation "polarization" => IsPolarization preservation square universality A hA geometry
  MA evaluation stability composition unitCoherence associativity comparison symmetry

/-- The actual finite Weil pairing of periods divided by `n`, where the
second torsion point is carried by the algebraic polarization to the dual.
The resulting root of unity is evaluated in the original complex field. -/
def complexPolarizationWeilValue (lam : A ⟶ DA) (n : ℕ) (hn : 0 < n)
    (x y : u.periodLattice) : ℂ :=
  let value := finiteWeilLevelBilinearMap preservation composition unitCoherence associativity
    comparison symmetry stability hA MA evaluation n complexTest (u.periodTorsionMap n hn x)
    (Tate.levelMap complexTest (groupHom lam) n (u.periodTorsionMap n hn y))
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom value.toMul.val.val

/-- The polarization comparison for the given complex abelian scheme and
the chosen sign of the exponential generator. -/
def ComplexPolarizationRiemannAt (ε : ℤ) : Prop :=
  ∃ e : {lam : A ⟶ DA // polarization lam} ≃ ComplexRiemannForm u.periodLattice,
    ∀ (lam : {lam : A ⟶ DA // polarization lam}) (n : ℕ) (hn : 0 < n)
      (x y : u.periodLattice),
      complexPolarizationWeilValue preservation composition unitCoherence associativity
        comparison symmetry stability A u hA geometry MA evaluation lam.val n hn x y =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ε : ℂ) / n) ^ (e lam).integralForm x y

/-- Polarizations of an actual complex abelian scheme correspond to the
positive integral Riemann forms on its actual periods. The finite-level
Weil pairing is the exponentiation of the integral form, with one common
choice between the two exponential generators and their inverses. -/
def ComplexPolarizationRiemannStatement : Prop :=
  ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    ∀ (preservation : pullbackTensorComparisonIsIsoStatement.{0})
      (composition : PullbackTensorCompositionStatement.{0})
      (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
      (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
      (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
      (symmetry : PullbackTensorSymmetryStatement.{0})
      (stability : PicardZeroPullbackStatement.{0})
      (square : MumfordBundlePicardZeroStatement.{0})
      (universality : PicardZeroUniversalBaseChangeStatement.{0})
      (A : AbelianScheme ComplexBase) (u : ComplexExponential A)
      (hA : HasDualScheme A) (geometry : DualSchemeGeometry A hA)
      (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
      (evaluation : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
        structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA))),
      ComplexPolarizationRiemannAt preservation composition unitCoherence associativity
        comparison symmetry stability square universality A u hA geometry MA evaluation ε

end Langlands.AbelianScheme
