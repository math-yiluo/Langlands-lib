import Langlands.Endoscopy.Weighted.DiagramInnerClass
import Langlands.Endoscopy.Weighted.DiagramLeviCover

/-! # Translating the covering Lie class by the ambient central parameter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory GroupScheme LocalDuality CentralProjection
open scoped _root_.CategoryTheory.MonObj TensorProduct

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n : DiagramPinned F K} {L : DiagramLieData m a h b g}

/-- The torus of the inner Levi identified with the barred ambient torus.
The identification restricted to the ambient centre respects the star actions. -/
structure DiagramShiftData (I : DiagramInnerData L p) (n : DiagramPinned F K) where
  f : p.group ⟶ n.group
  cover : IsAmbientLeviCover (p := p) (n := n) f
  inner : g.datum.Y ≃ₗ[ℤ] n.datum.Y
  torus : IsLeviTorusMap (p := p) (n := n) f
    (inner.toLinearMap.comp (L.C.e.comp I.inner.symm.toLinearMap))
  index : p.datum.I ≃ n.datum.I
  roots : ∀ i y, n.datum.datum.root' (index i) (inner y) =
    g.datum.datum.root' (I.ambient i) y
  center : centralLattice g.datum →ₗ[ℤ] centralLattice n.datum
  central : ∀ y, (center y).val = inner y.val
  star : ∀ (σ : K ≃ₐ[F] K) y,
    center (diagramCenterAction g.datum (pinningStar g.pin σ).val y) =
      diagramCenterAction n.datum (pinningStar n.pin σ).val (center y)

namespace DiagramShiftData

variable {I : DiagramInnerData L p} (D : DiagramShiftData I n)

/-- Transport the rational central parameter through its torus coordinates. -/
def Transports (Zbar : g.lie) (Z : n.lie) : Prop :=
  ∃ w, IsDiagramCentralLie g.pin w Zbar ∧
    IsDiagramCentralLie n.pin (D.center.baseChange K w) Z

/-- The full ambient coordinate, viewed in the torus of the inner Levi. -/
def point (u : K ⊗[ℤ] b.datum.Y) (v : DiagramCenter K h.datum)
    (w : DiagramCenter K g.datum) : ToralPoint n.datum K :=
  diagramToralPoint n.datum K
    (D.inner.toLinearMap.baseChange K (diagramSecondCoordinates K L.C (u, v, w)))

/-- The argument of the exponential in the rational Levi. -/
def shift (Z : n.lie) (X : p.lie) : n.lie := Lie.targetMapLinear D.f F X + Z

end DiagramShiftData

/-- The shifted class agrees with the rational locus of the full toral
point, equivariantly for conjugation by the rational Levi. -/
def DiagramLeviShiftStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {m a h b g p n : DiagramPinned F K} {L : DiagramLieData m a h b g}
    {I : DiagramInnerData L p} (D : DiagramShiftData I n) u v w,
    ToralRegular (diagramToralPoint g.datum K (diagramSecondCoordinates K L.C (u, v, w))) →
    ∀ Zbar, IsDiagramCentralLie g.pin w Zbar →
      let U := stableToralClass h.pin (L.barredPoint u v)
      let V := stableToralClass n.pin (D.point u v w)
      U.Nonempty →
      ToralRegular (D.point u v w) ∧
      (∃! Z, D.Transports Zbar Z) ∧
      ∀ Z, D.Transports Zbar Z →
        IsDiagramCentralLie n.pin (D.center.baseChange K w) Z ∧
        Set.BijOn (D.shift Z) (I.classOf U) V ∧
        (∀ Y ∈ V, ∀ Y', Y' ∈ V ↔ LieConjugateOver K Y Y') ∧
        ∃! ρ : Lie.AffinePoints n.group F →* Module.End F p.lie,
          ∀ r X, D.shift Z (ρ r X) = adjoint n.group F r (D.shift Z X)

end Langlands.Endoscopy.Weighted
