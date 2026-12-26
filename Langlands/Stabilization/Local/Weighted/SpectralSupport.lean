import Langlands.Stabilization.Local.Weighted.SpectralPhi
import Langlands.Stabilization.Local.WeightedPadic.HeightSupport
import Langlands.Stabilization.Local.PadicTraceBound

/-! # Imaginary twists in relative height coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.LeviSpectrum

open GroupScheme Endoscopy.SimultaneousTransfer HarmonicAnalysis Spectral WeightedPadic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X Y : SourceSpace F}
  {L : SourceLevi X Y} (S : LeviSpectrum L)

/-- Recenter the ambient height at the image of the Levi origin. -/
def relativeChart (L : SourceLevi X Y) (B : SpectralFrame X) :
    HeightChart (rationalPoints X.G) (heightLattice B.n) :=
  heightCoordinates (twistedHeight X.α) B.e (-B.e ((twistedHeight X.α).height L.L.z))

/-- The linear projection after recentering. -/
def relativeProjection (B : SpectralFrame X) : heightLattice S.n →+ heightLattice B.n :=
  B.e.toAddMonoidHom.comp ((leviHeightLinear L.L).comp S.e.symm.toAddMonoidHom)

/-- The indexed compact traces are the imaginary twists of the indicated
unitary representations, with the source Haar measure and chart origins. -/
def RealizesTraces (π : S.I → PadicTraceBound.Unitary.{0} Y) : Prop :=
  let D := heightCoordinates (twistedHeight Y.α) S.e 0
  ∀ i t f, S.P.spectrum.trace i t ((sourceChart Y).compact.classOf f) =
    imaginaryTrace D.linear D.loc D.origin Y.D.dg (π i).ρ (π i).admissible
      (π i).A.toLinearEquiv.toLinearMap t f

end Langlands.Stabilization.Local.Weighted.LeviSpectrum
