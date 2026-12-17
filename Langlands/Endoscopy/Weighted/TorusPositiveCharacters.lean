import Langlands.Endoscopy.Weighted.TorusPositive
import Langlands.Galois.Local.SeparableInertiaDefinitions
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Rational.Characters

/-! # The positive subgroup detected by geometric characters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Endoscopy.Weighted

universe u

/-- A torus point is topologically unipotent exactly when every character over
    the separable closure takes it to a principal unit. -/
def TorusPositiveCharactersStatement {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp) : Prop :=
  ∀ t : rationalPoints T.toGrp, t ∈ torusPositive T hT ↔
    ∀ χ : rationalCharacters (baseChanged F (SeparableClosure F) T.toGrp),
      sepClosureValuation F ((rationalCharacterEval χ
        (rationalExtend F (SeparableClosure F) T.toGrp t) : SeparableClosure F) - 1) < 1

end Langlands.Endoscopy.Weighted
