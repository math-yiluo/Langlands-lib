import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalContinuationStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMinimalContinuationStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMinimalBruhatStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOpenCellSectionsStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetWhittakerStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanQuotientStagesStatement

/-! # Descent of Jacquet continuation from minimal principal series -/

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

universe u v b

/-- Continuation descends through the quotient in stages by comparing the
pullbacks of the convergent Jacquet integrals one open orbit at a time. -/
def CuspidalJacquetDescent : Prop :=
  MinimalJacquetContinuation.{u,v,b} →
  MinimalWhittakerBruhat.{u,v,b} →
  OpenCellJacquetSections.{u,v,b} →
  CuspidalQuotientStages.{u,v,b} →
  JacquetIntegralWhittaker.{u,v,b} →
  CuspidalJacquetContinuation.{u,v,b}

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
