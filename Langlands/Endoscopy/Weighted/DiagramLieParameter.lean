import Langlands.Endoscopy.Weighted.DiagramLieCover

/-! # The rational Lie parameter of a centralizer diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard
open scoped _root_.CategoryTheory.MonObj TensorProduct

/-- A field group with a pinning over the splitting field, for use at one
vertex of a diagram. -/
structure DiagramPinned (F K : Type) [Field F] [Field K] [Algebra F K] where
  group : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffineHom group.X.hom]
  [finiteType : LocallyOfFiniteType group.X.hom]
  pin : GaloisPinningData F K group

attribute [instance] DiagramPinned.affine DiagramPinned.finiteType

variable {F K : Type} [Field F] [Field K] [Algebra F K]

abbrev DiagramPinned.datum (m : DiagramPinned F K) := pinningDatum m.pin
abbrev DiagramPinned.lie (m : DiagramPinned F K) := Additive (lieKernel m.group F)

/-- The first centralizer `m`, the barred endoscopic group `h`, their
respective derived covers `a,b` and the barred ambient group `g`.
The comparison of Galois actions is given on the integral tori. -/
structure DiagramLieData (m a h b g : DiagramPinned F K) where
  D : BasedDatum.{0,0,0}
  E : BasedDatum.{0,0,0}
  T : DiagramTorusMaps D m.datum E a.datum b.datum
  P : DiagramRootTable T
  C : DiagramAmbient P h.datum g.datum
  firstMap : a.group ⟶ m.group
  secondMap : b.group ⟶ h.group
  firstCover : IsDiagramLieCover a.pin m.pin firstMap T.e₁.toIntLinearMap C.firstIndex
  secondCover : IsDiagramLieCover b.pin h.pin secondMap
    (C.h.symm.toLinearMap.comp T.e₂.toIntLinearMap) C.secondIndex
  first : DiagramSemisimple a.datum
  second : DiagramSemisimple b.datum
  transport : ∀ σ : K ≃ₐ[F] K, Nonempty (DiagramTransport C
    (pinningStar a.pin σ).val (pinningStar b.pin σ).val
    (pinningStar m.pin σ).val (pinningStar h.pin σ).val (pinningStar g.pin σ).val)

namespace DiagramLieData

variable {m a h b g : DiagramPinned F K} (L : DiagramLieData m a h b g)

/-- Toral coordinates of the original Lie element. -/
def sourcePoint (x : K ⊗[ℤ] a.datum.Y) (y : DiagramCenter K m.datum) : ToralPoint m.datum K :=
  diagramToralPoint m.datum K (diagramFirstCoordinates K L.T (x, y))

/-- Toral coordinates of the barred endoscopic Lie element. -/
def barredPoint (u : K ⊗[ℤ] b.datum.Y) (v : DiagramCenter K h.datum) : ToralPoint h.datum K :=
  diagramToralPoint h.datum K (diagramBarredCoordinates K L.C (u, v))

/-- A geometric torus representative of `Y` relates the rational class
on the barred endoscopic group and the central term on the ambient group. -/
def IsParameter (Y : m.lie) (q : Set h.lie × g.lie) : Prop :=
  ∃ s z, IsDiagramSplitting K L.C s z ∧ ∃ x y,
    ToralRegular (L.sourcePoint x y) ∧ Y ∈ stableToralClass m.pin (L.sourcePoint x y) ∧
    q.1 = stableToralClass h.pin (L.barredPoint (s x) (z y).1) ∧
    IsDiagramCentralLie g.pin (z y).2 q.2

/-- Rational decompositions for the chosen coordinates, with the cover
classes related by the nonstandard transport. -/
def Realizes (ψ : Isogeny a.datum b.datum) (Y : m.lie) (q : Set h.lie × g.lie)
    (x : K ⊗[ℤ] a.datum.Y) (y : DiagramCenter K m.datum)
    (u : K ⊗[ℤ] b.datum.Y) (v : DiagramCenter K h.datum)
    (w : DiagramCenter K g.datum) : Prop :=
  ToralRegular (L.barredPoint u v) ∧
  q.1 = stableToralClass h.pin (L.barredPoint u v) ∧
  IsDiagramCentralLie g.pin w q.2 ∧
  ∃ (Ysc : a.lie) (YZ : m.lie) (YbarSc : b.lie) (YbarZ : h.lie),
    Y = Lie.targetMapLinear L.firstMap F Ysc + YZ ∧
    IsDiagramCentralLie m.pin y YZ ∧ IsDiagramCentralLie h.pin v YbarZ ∧
    Ysc ∈ stableToralClass a.pin (diagramToralPoint a.datum K x) ∧
    YbarSc ∈ stableToralClass b.pin (diagramToralPoint b.datum K u) ∧
    (∃ r : ToralUnits ψ K,
      diagramToralPoint b.datum K u = toralTransport ψ K r (diagramToralPoint a.datum K x)) ∧
    Lie.targetMapLinear L.secondMap F YbarSc + YbarZ ∈ q.1

end DiagramLieData

/-- Rational transfer in the direction of the inverse diagram isogeny.
The pair is determined by the stable class of the original element. -/
def DiagramLieParameterStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {m a h b g : DiagramPinned F K} (L : DiagramLieData m a h b g),
    IsQuasiSplit b.group →
    (∃ ψ, IsDiagramIsogeny L.P ψ) ∧ (∃ s z, IsDiagramSplitting K L.C s z) ∧
    ∀ X, ToralRegular X → ∀ Y ∈ stableToralClass m.pin X,
      (∃! q, L.IsParameter Y q) ∧
      ∀ q, L.IsParameter Y q →
        q.1.Nonempty ∧
        (∀ Y', LieConjugateOver K Y Y' → L.IsParameter Y' q) ∧
        (∃ x y, L.sourcePoint x y = X) ∧
        ∀ ψ, IsDiagramIsogeny L.P ψ → ∀ s z, IsDiagramSplitting K L.C s z →
        ∀ x y, L.sourcePoint x y = X →
          L.Realizes ψ Y q x y (s x) (z y).1 (z y).2


end Langlands.Endoscopy.Weighted
