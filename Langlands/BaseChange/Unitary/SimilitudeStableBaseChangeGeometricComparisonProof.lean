import Langlands.BaseChange.Unitary.SimilitudePointwiseOrbitalDisintegrationProof
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDisintegrationOfPointwiseProof
import Langlands.BaseChange.Unitary.SimilitudeGeometricComparisonOfDisintegrationProof

/-! # Geometric comparison for definite unitary similitude groups -/

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types true
set_option backward.isDefEq.respectTransparency true

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

/-- The rational class count, the pointwise comparison and summation over
the finite local fibres give the weighted geometric comparison. -/
theorem similitudeStableBaseChangeGeometricComparison :
    SimilitudeStableBaseChangeGeometricComparison D :=
  similitudeGeometricComparisonOfDisintegration D
    (similitudeOrbitalDisintegrationOfPointwise D (similitudePointwiseOrbitalDisintegration D))

end Langlands.BaseChange.Unitary
