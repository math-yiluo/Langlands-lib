import Langlands.Endoscopy.Weighted.DiagramLeviShift
import Langlands.Endoscopy.Weighted.DiagramToralTransport
import Langlands.Endoscopy.Weighted.GeometricLie

/-! # The geometric orbit of a central shift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped GeometricLie CategoryTheory.MonObj TensorProduct

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
  {m a h b g p n : DiagramPinned F K} {L : DiagramLieData m a h b g}
  {I : DiagramInnerData L p}

namespace DiagramShiftData

variable (D : DiagramShiftData I n) (f : n.group ⟶ M)

/-- Extend the rational central term to the geometric field and
add it to the differential image of a covering Lie vector. -/
def geometricShift (Z : n.lie) (X : Additive (lieKernel p.group K)) :=
  Lie.targetMapLinear D.f K X + lieKernelMapLinear n.group (Algebra.ofId F K) Z

/-- The geometric locus determined by the barred rational class and
the transported central term, including all choices of toral representative. -/
def geometricOrbit (U : Set h.lie) (Z : n.lie) : Set (Additive (lieKernel M K)) :=
  {V | ∃ t, (U ∩ stableToralClass h.pin t).Nonempty ∧
    ∃ X ∈ diagramTorusImages p (M := p.group) p.pin.toSplitPinning.inclusion (I.point t),
      ∃ r : GeometricLie.Points K n.group,
        Lie.targetMapLinear f K (r • D.geometricShift Z X) = V}

end DiagramShiftData

/-- The orbit of the toral image in the original Lie algebra depends
only on the barred stable class and the transported central term.
Its Galois stability does not require a rational point in the inner form. -/
def DiagramShiftStabilityStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    {m a h b g p n : DiagramPinned F K} {L : DiagramLieData m a h b g}
    {I : DiagramInnerData L p} (D : DiagramShiftData I n)
    (i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K M) (f : n.group ⟶ M),
    let N := (n.group.affinePointsTarget f (CommAlgCat.of F K)).range
    IsDiagramTorusTransport g n i f D.inner N 1 →
    ∀ u v w,
      let X := diagramToralPoint g.datum K (diagramSecondCoordinates K L.C (u, v, w))
      let U := stableToralClass h.pin (L.barredPoint u v)
      ToralRegular X → U.Nonempty →
      ∀ Zbar, IsDiagramCentralLie g.pin w Zbar → ∀ Z, D.Transports Zbar Z →
      ∀ Z₀ ∈ diagramTorusImages g i X,
        D.geometricOrbit f U Z = {V | ∃ r ∈ N, r • Z₀ = V} ∧
        ∀ σ : K ≃ₐ[F] K, ∃ r ∈ N, σ • Z₀ = r • Z₀


end Langlands.Endoscopy.Weighted
