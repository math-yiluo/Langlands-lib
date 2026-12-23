import Langlands.Endoscopy.TransferFactor.TransportSteps
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRoots
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximal
import Langlands.GroupScheme.Reductive.RegularCentralizerNormalizer

/-! # Statement: reduction of the endoscopic centralizer step to results on reductive groups -/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- `EndoscopicCentralizerLeTorusStatement` follows from three results on reductive groups:
points commuting with a regular point of a maximal torus normalize it
(`RegularCentralizerNormalizerStatement`), a torus conjugate on separably closed points to the
pinned torus is a maximal torus (`ConjugatingIsoMaximalTorusStatement`), and such a conjugation
carries the pinned roots and coroots to those of the torus (`ConjugatingIsoRootsStatement`). -/
def EndoscopicCentralizerReductionStatement : Prop :=
  Langlands.GroupScheme.RegularCentralizerNormalizerStatement.{u} →
    ConjugatingIsoMaximalTorusStatement.{u} → ConjugatingIsoRootsStatement.{u} →
    EndoscopicCentralizerLeTorusStatement.{u}

end Langlands.Endoscopy.TransferFactor
