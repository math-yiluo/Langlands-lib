import Langlands.Endoscopy.Weighted.EllipticLiftFiniteness
import Langlands.Endoscopy.Weighted.RelativeLeviRoots
import Langlands.Endoscopy.Weighted.TorusLeviChart

/-! # The two full elliptic families in common root coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u
variable {D K B H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The semisimple covers for a lift before restricting to a Levi. -/
structure LiftRootTable (D H B : BasedDatum.{0,0,0}) where
  A : BasedDatum.{0,0,0}
  F : BasedDatum.{0,0,0}
  T : DiagramTorusMaps D H B A F
  table : DiagramRootTable T

/-- The twisted induction, the two base centres and the diagram for each
lift. The real coordinates are taken on the full ambient dual torus. -/
structure EllipticRootBase (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ]
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  X : EndoscopicLifts (DualTorus D)
  P : PlacedInduction D Γ X
  twisted : P.Twisted
  levis : X.StandardLevis
  induced : ∀ q, TorusLeviChart P.M'.onTorusData (P.Gs q).onTorusData
  equations : LiftRootEquations P
  Mε : TorusPlacedDual D Γ
  subsystem : P.M'.onTorusData.CorootSubsystem Mε
  R : TorusPlacedDual K Γ
  i : K.Y →+ D.Y
  j : B.Y →+ K.Y
  h : E ≃ₗ[ℝ] DualDirections D
  r : E →ₗ[ℝ] DualDirections Mε.datum
  coordinates : ∀ x, h x ∈ torusDirections D Mε.fixed →
    (r x).comp Mε.placement.characters = h x
  restrictR : (torusDirections D Mε.fixed).map (restrictDirections (D := D) (B := K) i) =
    torusDirections K R.fixed
  s : DualTorus B
  parameter : s = dualProjection (D := D) (E := B) (i.comp j) X.s
  diagram : X.toLiftCoset.Lift → LiftRootTable D Mε.datum B
  quotient : ∀ q, (diagram q).T.π = Mε.placement.characters
  projection : ∀ q, (diagram q).T.f = i.comp j
  twist : ∀ q, (diagram q).T.θ = P.θ.val
  centralizer : ∀ q (z : X.fixedM), QuotientGroup.mk (X.s * z.val) = q.val →
    (diagram q).T.e₂ '' Set.range (diagram q).F.datum.coroot =
      {y ∈ Set.range B.datum.coroot | (s * dualProjection (D := D) (E := B) (i.comp j) z.val)
        (.ofAdd y) = 1}

namespace EllipticRootBase
variable (S : EllipticRootBase D K B Γ E)

def aR : Submodule ℝ E := (torusDirections D S.Mε.fixed).comap S.h.toLinearMap

def a : E →ₗ[ℝ] DualDirections B :=
  (restrictDirections (D := D) (B := B) (S.i.comp S.j)).comp S.h.toLinearMap

abbrev Lift := S.X.toLiftCoset.Lift

abbrev Bar := RelativeLeviRoots B S.a B.datum.coroot S.aR

def first (q : S.Lift) (i : (S.diagram q).A.I) :=
  (S.diagram q).T.e₁ ((S.diagram q).A.datum.coroot i)

abbrev Eps (q : S.Lift) := RelativeLeviRoots S.Mε.datum S.r (S.first q) S.aR

def forward (q : S.Lift) (L : S.Bar) : S.Eps q :=
  .centralizer _ _ _ _ L.space

def backward (q : S.Lift) (l : S.Eps q) : S.Bar :=
  .centralizer _ _ _ _ l.space

/-- The two barred groups of a Levi before and after passage to the
adjoint dual group, and the induction to that Levi. -/
structure BarredRow (L : S.Bar) where
  G : TorusPlacedDual K Γ
  chart : TorusLeviChart S.R G
  roots : G.placement.characters '' (S.j '' (B.datum.coroot '' L.roots)) =
    Set.range G.datum.datum.coroot
  Y : EndoscopicLifts (DualTorus B)
  P : PlacedInduction B Γ Y
  ordinary : P.Ordinary
  parameter : Y.s = S.s
  original : TorusLeviChart P.M.onTorusData P.G.onTorusData
  originalRoots : P.G.placement.characters '' (B.datum.coroot '' L.roots) =
    Set.range P.G.datum.datum.coroot
  induced : ∀ p, TorusLeviChart P.M'.onTorusData (P.Gs p).onTorusData
  inducedRoots : ∀ p (t : Y.fixedM), QuotientGroup.mk (Y.s * t.val) = p.val →
    (P.Gs p).placement.characters ''
      {y ∈ B.datum.coroot '' L.roots | (Y.s * t.val) (.ofAdd y) = 1} =
        Set.range (P.Gs p).datum.datum.coroot
  equations : LiftRootEquations P
  restrictR : (torusDirections K S.R.fixed).map (restrictDirections (D := K) (B := B) S.j) =
    torusDirections B Y.fixedM
  ambient : S.X.fixedG ≤ Y.fixedG.comap (dualProjection (S.i.comp S.j))
  levi : S.X.fixedM ≤ Y.fixedM.comap (dualProjection (S.i.comp S.j))

/-- The dual of an epsilon Levi with the coroots of its centralizer. -/
structure EpsilonRow (q : S.Lift) (l : S.Eps q) where
  G : TorusPlacedDual D Γ
  chart : TorusLeviChart S.Mε G
  subsystem : (S.P.Gs q).onTorusData.CorootSubsystem G
  roots : chart.u '' Set.range G.datum.datum.coroot = S.first q '' l.roots

end EllipticRootBase

/-- All rows are indexed before imposing the two ellipticity and two
nonvanishing conditions. -/
structure EllipticRootFamily (S : EllipticRootBase D K B Γ E) where
  bar : ∀ L, S.BarredRow L
  eps : ∀ q l, S.EpsilonRow q l

namespace EllipticRootFamily
variable {S : EllipticRootBase D K B Γ E} (F : EllipticRootFamily S)

def proj (L : S.Bar) : LiftProjection S.X.toLiftCoset (F.bar L).Y.toLiftCoset :=
  ⟨dualProjection (S.i.comp S.j), (F.bar L).ambient, (F.bar L).levi⟩

/-- The diagram used to form `I`, `J`, `Common` and the two maps. -/
def diagram : EllipticDiagram (DualTorus D) (DualTorus B) E S.Bar where
  twisted := S.X
  barred L := (F.bar L).Y
  proj := F.proj
  Epsilon := S.Eps
  forward := S.forward
  backward := S.backward
  aG := (torusDirections D S.X.fixedG).comap S.h.toLinearMap
  aM := (torusDirections D S.X.M').comap S.h.toLinearMap
  aR := S.aR
  aGs q := (torusDirections D (S.X.induced q)).comap S.h.toLinearMap
  aL L := L.space
  aε _ l := l.space

end EllipticRootFamily
end Langlands.Endoscopy.Weighted
