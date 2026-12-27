import Langlands.Stabilization.Ordinary.Local.TorusPointCharacters
import Langlands.Stabilization.Ordinary.Local.TorusPointVanishing

/-! # Reading the principal idèle tensor by algebraic characters -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Tate Langlands.Global
open Langlands.GroupScheme.TorusPointsTensorGalois Langlands.ClassFieldTheory.Local
open Langlands.Global.IdeleDensity
open scoped CategoryTheory.MonObj MonoidalCategory NumberField

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u

open TorusNorm

/-- Value in the splitting field of an algebraic character at a rational point. -/
def TorusNorm.rationalCharacter (F E : Type u) [Field F] [Field E] [Algebra F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (χ : characterLattice (baseChanged F E T)) :
    affinePoints T.toGrp (CommAlgCat.of F F) →* Eˣ :=
  (splitCharacter F E E T χ).comp (GaloisPoint.extend F E T.toGrp)

/-- Contraction at a rational point, its local components and its boundedness
outside the distinguished and split places are read off from character values. -/
def TorusRationalCharactersStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left],
    IsSplitTorus (baseChanged F E T).toGrp →
    let D := latticeRepresentation F E T
    let X := characterLattice (baseChanged F E T)
    let φ := latticeForm (baseChanged F E T)
    ∀ (y : affinePoints T.toGrp (CommAlgCat.of F F)) (a : (unitsRepresentation F E ⊗ D).ρ.invariants),
      GaloisPoint.extend F E T.toGrp y = (coefficientEvaluation F E T a.val).toMul →
      (∀ χ : X, contract (unitsRepresentation F E) (D := D) (φ χ) a.val =
        Additive.ofMul (rationalCharacter F E T χ y)) ∧
      (∀ (W : Finset (FinitePlace E)) (χ : X), (coordinates D W (principal D a) (φ χ)).toMul =
        localDiagonal W (rationalCharacter F E T χ y)) ∧
      ∀ V : Finset (FinitePlace F), outsideValues D V (principal D a) = 0 ↔
        ∀ w : FinitePlace E, Outside V w → ∀ χ : X,
          w.valuation E (rationalCharacter F E T χ y : E) = 1

end Langlands.Stabilization.Ordinary.Local
