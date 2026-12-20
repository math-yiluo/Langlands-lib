import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # Haar characters of the two slice derivatives -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory

universe f m t

/-- The shear and the interchange of the two fixed directions have unit
modulus. The moving block alone gives the density ratio. -/
def SliceModulusStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F]
    {M : Type m} [NormedAddCommGroup M] [NormedSpace F M] [ProperSpace M]
    {T : Type t} [NormedAddCommGroup T] [NormedSpace F T] [ProperSpace T]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace T] [BorelSpace T]
    (C : M ≃L[F] M) (D : T →L[F] T),
    ∃ A B : ((M × T) × T) ≃L[F] ((M × T) × T),
      (∀ x y z, A ((x,y),z) = ((x,z),y + D z)) ∧
      (∀ x y z, B ((x,y),z) = ((C x,y),z)) ∧
      addEquivAddHaarChar A.toContinuousAddEquiv = 1 ∧
      addEquivAddHaarChar B.toContinuousAddEquiv = addEquivAddHaarChar C.toContinuousAddEquiv

end Langlands.Endoscopy.Generic
