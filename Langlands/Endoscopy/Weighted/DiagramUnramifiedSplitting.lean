import Langlands.Endoscopy.Weighted.DiagramUnramifiedDifferential
import Langlands.Endoscopy.Weighted.DiagramToralTransport

/-! # Geometric torus representatives for the three summands of the inverse -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison DiagramReferenceCoordinates

universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε}

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

variable {m a h b g : DiagramPinned F (SeparableClosure F)} {L : DiagramLieData m a h b g}
  {C : DiagramReferenceCoordinates D L.D m.datum}

/-- Torus isomorphisms realizing the two identifications of lattices.
The source torus belongs to the first centralizer and the target torus
to the connected twisted centralizer. -/
structure DiagramUnramifiedCharts (Q : DiagramUnramified O ε) (L : DiagramLieData m a h b g)
    (C : DiagramReferenceCoordinates D L.D m.datum) where
  first : m.pin.toSplitPinning.torus ≅ (𝕋).obj Q.pair.B
  second : g.pin.toSplitPinning.torus ≅ (𝕋).obj Q.torus.W
  first_eq : ∀ u : m.datum.Y, C.endoscopic Q (u ≫ first.hom) = u
  second_eq : ∀ u : g.datum.Y, C.fixed Q (u ≫ second.hom) = L.C.g u

namespace DiagramUnramifiedCharts

attribute [local instance] affineSource affineTarget affineFixed

local instance affineEndo : IsAffineHom Q.pair.E.X.hom := Q.pair.redE.isAffineHom
local instance affineGroup : IsAffineHom D.G.X.hom := D.redG.isAffineHom

variable (U : DiagramUnramifiedCharts Q L C)
  {P : C.Comparison Q} (R : Differential P)

/-- The source torus in the centralizer of `ε`. -/
def source : m.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F Ω Q.pair.E :=
  CommGroupScheme.groupHom U.first.hom ≫ (𝔹).map Q.pair.b

/-- The barred ambient torus in the connected centralizer of `η`. -/
def target : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F Ω Q.point.twist.D :=
  CommGroupScheme.groupHom U.second.hom ≫ (𝔹).map Q.torus.a

/-- The geometric source vector before choosing a rational representative. -/
def sourceVector (x : Ω ⊗[ℤ] a.datum.Y) (y : DiagramCenter Ω m.datum) :=
  Lie.targetMapLinear Q.pair.b Ω (R.tangent (diagramFirstCoordinates Ω L.T (x, y)))

/-- The vector in the original group obtained by the inverse differential. -/
def targetVector (x : Ω ⊗[ℤ] a.datum.Y) (y : DiagramCenter Ω m.datum) :=
  Lie.targetMapLinear (Q.torus.w ≫ Q.pair.s) Ω
    (R.inverse (R.tangent (diagramFirstCoordinates Ω L.T (x, y))))

/-- The same inverse differential realizes every splitting of the
diagram and gives both geometric torus images. -/
def Realizes : Prop :=
  IsMaximalTorus U.source ∧ IsMaximalTorus U.target ∧
  ∀ s z, IsDiagramSplitting Ω L.C s z → ∀ x y,
    diagramTorusImages m U.source (L.sourcePoint x y) = {sourceVector (L := L) R x y} ∧
    diagramTorusImages g (U.target ≫ (𝔹).map Q.point.twist.i)
      (diagramToralPoint g.datum Ω (diagramSecondCoordinates Ω L.C (s x, z y))) =
        {targetVector (L := L) R x y}

end DiagramUnramifiedCharts

/-- Under agreement of the twist and projection, the geometric charts
exist and realize the full splitting of the Lie parameter. -/
def DiagramUnramifiedSplittingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v}
    {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
    {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    {Q : DiagramUnramified O ε} {m a h b g : DiagramPinned F (SeparableClosure F)}
    {L : DiagramLieData m a h b g} {C : DiagramReferenceCoordinates D L.D m.datum}
    {P : C.Comparison Q} (R : Differential P),
    C.θ = L.T.θ → C.projection = L.T.π →
    Nonempty (DiagramUnramifiedCharts Q L C) ∧
      ∀ U : DiagramUnramifiedCharts Q L C, U.Realizes R


end Langlands.Endoscopy.Weighted
