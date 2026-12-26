import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
import Langlands.LocalFactor.ArchimedeanPresentationExistence

/-!
# Presentations of the weight representations of archimedean classical parameters

The weight representations `J.V β` of an archimedean classical parameter are
continuous representations on carriers in `Type`. When the complex Weil group acts
on each of them by semisimple operators, the existence theorems of
`Langlands.LocalFactor.ArchimedeanPresentationExistence` give a complex
presentation of every weight representation of a parameter of `ComplexWeil`, and a
real presentation of every weight representation of a parameter of `RealWeil`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open VirtualRepresentation LiftScalar ClassicalTits ClassicalWeight ClassicalFold
open ClassicalPinned ArchimedeanLift
open scoped Classical

namespace ArchimedeanClassical

variable {k : Kind} {n : ℕ} {L : Levi k n} {P : Path (Weight n)}

/-- Chosen complex presentations of all weight representations of a parameter of the
complex Weil group that acts by semisimple operators. -/
def Parameter.complexPresentations {w : ComplexWeil} {η : ComplexWeil →ₜ* ℂˣ}
    (J : Parameter w η L P)
    (hJ : ∀ β z, Module.End.IsSemisimple ((J.V β).val.representation z)) :
    ∀ β, ComplexPresentation (J.V β) :=
  fun β => ComplexPresentation.ofIsSemisimple (J.V β) (hJ β)

/-- Chosen real presentations of all weight representations of a parameter of the
real Weil group on which the complex Weil group acts by semisimple operators. -/
def Parameter.realPresentations {w : RealWeil} {η : RealWeil →ₜ* ℂˣ}
    (J : Parameter w η L P)
    (hJ : ∀ β z,
      Module.End.IsSemisimple ((J.V β).val.representation (RealWeil.ofComplex z))) :
    ∀ β, RealPresentation (J.V β) :=
  fun β => RealPresentation.ofIsSemisimple (J.V β) (hJ β)

/-- Weight representations with relatively compact image have complex presentations. -/
def Parameter.complexPresentationsOfCompact {w : ComplexWeil} {η : ComplexWeil →ₜ* ℂˣ}
    (J : Parameter w η L P) (hJ : ∀ β, (J.V β).val.HasRelativelyCompactImage) :
    ∀ β, ComplexPresentation (J.V β) :=
  J.complexPresentations fun β => isSemisimple_of_hasRelativelyCompactImage (hJ β)

/-- Weight representations with relatively compact image have real presentations. -/
def Parameter.realPresentationsOfCompact {w : RealWeil} {η : RealWeil →ₜ* ℂˣ}
    (J : Parameter w η L P) (hJ : ∀ β, (J.V β).val.HasRelativelyCompactImage) :
    ∀ β, RealPresentation (J.V β) :=
  J.realPresentations fun β z =>
    isSemisimple_of_hasRelativelyCompactImage (hJ β) (RealWeil.ofComplex z)

end ArchimedeanClassical

end Langlands.Endoscopy.GenericIntertwining
