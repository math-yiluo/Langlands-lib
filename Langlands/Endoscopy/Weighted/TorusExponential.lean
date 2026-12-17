import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Lie.BaseChange
import Mathlib.Analysis.Normed.Ring.Ultra

/-! # Character tests and the exponential radius on a local torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField
open Langlands.AlgebraicGeometry.PointTopology

universe u

section Evaluation

variable {F : Type u} [Field F] (E : Type u) [Field E] [Algebra F E]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Extend a rational Lie element to `E` and take the coefficient of ε after
applying a character over `E`. -/
def torusDifferential (χ : characterLattice ((CommGroupScheme.baseChange (baseMap F E)).obj T))
    (X : Additive (lieKernel T.toGrp F)) : E :=
  (Lie.characterValue χ ((Lie.kernelBaseChangeEquiv F E T.toGrp E).symm
    (lieKernelMap T.toGrp (Algebra.ofId F E) X.toMul)).val).val.snd

/-- Value of an `E`-character at the base change of a rational point. -/
def torusValue (χ : characterLattice ((CommGroupScheme.baseChange (baseMap F E)).obj T))
    (g : rationalPoints T.toGrp) : E :=
  (Lie.characterValue χ (rationalCoeffEquiv E (baseChanged F E T.toGrp)
    (rationalExtend F E T.toGrp g))).val

end Evaluation

/-- Character tests over a finite splitting field, including the strict radius
on both sides of the exponential correspondence. -/
def TorusExponentialStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type u) [NormedField E] [CharZero E] [IsUltrametricDist E] [CompleteSpace E]
    [Algebra F E] [FiniteDimensional F E], Continuous (algebraMap F E) →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.toGrp.X.hom],
    IsSplitTorus (baseChanged F E T.toGrp) → WaldspurgerGroupBound F T.toGrp →
    letI : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
    letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.toGrp.X
    let p := residueChar F
    ‖(p : E)‖ < 1 ∧
    (∀ X, IsTopNilpotent T.toGrp X ↔ ∀ χ, ‖torusDifferential E T χ X‖ < 1) ∧
    (∀ g, IsTopUnipotent p g ↔ ∀ χ, ‖torusValue E T χ g - 1‖ < 1) ∧
    (∀ X, IsTopNilpotent T.toGrp X →
      ∀ χ, ‖torusDifferential E T χ X‖ ^ (p - 1) < ‖(p : E)‖) ∧
    (∀ g, IsTopUnipotent p g → ∀ χ, ‖torusValue E T χ g - 1‖ ^ (p - 1) < ‖(p : E)‖) ∧
    (∀ X g, IsTopNilpotent T.toGrp X → (IsLieExponential T.toGrp X g ↔
      ∀ χ, HasSum (fun n : ℕ => torusDifferential E T χ X ^ n / (n.factorial : E))
        (torusValue E T χ g)))

end Langlands.Endoscopy.Weighted
