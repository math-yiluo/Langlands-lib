import Langlands.Stabilization.Descent.DescentFoldDiagrams
import Langlands.Stabilization.Descent.DescentDualDatum
import Langlands.Stabilization.Descent.NonstandardSubstitution

/-! # The geometric row at a member of the fibre of the projection -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients StableParameters TwistedElliptic GeometricRoot
open DescentRefinement ParticularLift EndoscopicTorus Elliptic Endoscopy.Parameter
open Endoscopy.Weighted Endoscopy.Nonstandard Nonstandard

universe u v z

namespace DescentGeometry

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {E : Expansion.{u} F V}
  {K : E.Torus} {p : Pair E.C} {L : QuasiSplitChart F} {S : EndoscopicTorus L}

/-- Restrict the dual point along the torus of the simply connected resolution. -/
def resolved (s : TorusDualPoints S.choice) : DescentDualDatum.Point S :=
  s.comp (AddMonoidHom.mk' (fun y : Adelic.X S.R.Tsc => y ≫ geomTorusMap S.R.r)
    (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)).toMultiplicative

/-- Coordinate data of the actual representative, before selecting the
roots at a child point or forming either derived cover. -/
structure AtRepresentative (K : E.Torus) (t : K.T) (A : Framed (E.S.input E.i).X E.C)
    (s : TorusDualPoints A.frame.T.choice) where
  w : E.C.W
  move : Transport E (K.q t) w
  raw : K.raw t = move.change.onPair
  B : Framed (E.S.input (E.child (K.q t)).val).X (E.B (K.q t))
  chart : ChildChart A B move.change (resolved (S := A.frame.T) s)
  compare : PrenormParameters.Comparison B.model
  chambers : PrenormParameters.ChamberComparison compare
  same : HEq (E.H (E.child (K.q t)).val) chambers.H

/-- Ordinary labels of the projection at the fixed parent parameter. -/
structure Projection (C : DescentComparison.Data.{u,v,u,z} K p)
    (A : Framed (E.S.input E.i).X E.C) (tag : K.T → TorusDualPoints A.frame.T.choice) where
  D : Endoscopy.Generic.MatrixLGroup (E.S.input E.i).X.base.W
  chart : ParticularAdjoint.Chart (T := A.frame.T) (A.read p.mu) D
  table : ParticularAdjoint.Table chart
  e : C.Y.H ≃ ↥table.carrier
  reads : (table.labels C e).Reads tag

namespace AtRepresentative

variable {A : Framed (E.S.input E.i).X E.C} {y : K.Triple p}
  {s : TorusDualPoints A.frame.T.choice} (R : AtRepresentative K y.1 A s)

/-- The same frame, torus representative, raw pair and action on absolute roots. -/
def site (Q : A.frame.T.Geom) (b : Q.P.Base) (hb : StableBase A.frame Q b)
    (U : AmbientAction A.model (A.source ▸ K.raw y.1 y.2.val) Q) : Site K p y :=
  ⟨A, Q, b, hb, resolved (S := A.frame.T) s, U⟩

/-- Use the given chart on the same raw map. -/
def child (Q : A.frame.T.Geom) (b : Q.P.Base) (hb : StableBase A.frame Q b)
    (U : AmbientAction A.model (A.source ▸ K.raw y.1 y.2.val) Q) :
    (site (A := A) (y := y) (s := s) Q b hb U).Child :=
  ⟨⟨R.move.change, R.move.endoscopic, R.raw⟩, R.B, R.chart, R.compare, R.chambers, R.same⟩

end AtRepresentative

namespace Site.Diagrams

variable {y : K.Triple p} {D : Site K p y} {Z : D.Direction} (P : D.Diagrams Z)
  {G B : Pinned F}

/-- The projection square, on the groups of a given nonstandard triple. -/
structure Selection (T : Triple G B) where
  X : DiagramDerivedCover G P.H
  Y : DiagramDerivedCover B P.J
  first : CoverIsogeny.Based X
  second : CoverIsogeny.Based Y
  square : P.C.Square X Y T

/-- Use the same lifts for the two diagrams, the geometric row and its profiles. -/
def Realizes (T : Triple G B) (W : P.Selection T) : Prop :=
  ∃ t a b, P.C.Lifts D.fold W.X W.Y T a b ∧ (D.row T t a b).Realized ∧ D.Profiles T a b

end Site.Diagrams

namespace Projection

variable {C : DescentComparison.Data.{u,v,u,z} K p} {A : Framed (E.S.input E.i).X E.C}
  {tag : K.T → TorusDualPoints A.frame.T.choice} (P : Projection C A tag)

/-- Read the first system at the actual projected label, using the dual
point of that label on each active coroot. -/
def first (h : C.Y.H) : Pairs A.frame.T.Usc :=
  OrbitRoot.prePair '' {a : A.frame.T.OrbitRoot | ∃ ha : a.active (A.read p.mu),
    P.table.point P.e h (ofAdd (ParticularAdjoint.weight (T := A.frame.T) (A.read p.mu) a ha)) = 1}

end Projection
end DescentGeometry

open DescentGeometry

/-- Construct a triple at the given summand. A chosen row of tests can
also use these diagrams on its own triple via the same square. -/
def DescentRowOccurrenceStatement : Prop :=
  DescentChildSystemsStatement.{u} → DescentFoldDiagramsStatement.{u} →
  DescentActiveCoverStatement → DescentPinnedSystemStatement → DescentBasedCoversStatement →
  DescentAmbientActionStatement → DescentAmbientPinStatement → DescentRootFoldingStatement →
  DescentFoldCoversStatement → NonstandardProfilesStatement → DescentRowAssemblyStatement.{u} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {E : Expansion.{u} F V}
    {K : E.Torus} {p : Pair E.C} (C : DescentComparison.Data.{u,v,u,z} K p)
    (A : Framed (E.S.input E.i).X E.C) (tag : K.T → TorusDualPoints A.frame.T.choice)
    (P : Projection C A tag) (h : C.Y.H) (k : K.J p C.Y C.π h)
    (R : AtRepresentative K k.val.1 A (tag k.val.1)),
    (∃ (Q : A.frame.T.Geom) (b : Q.P.Base), StableBase A.frame Q b) ∧
    ∀ (Q : A.frame.T.Geom) (b : Q.P.Base) (hb : StableBase A.frame Q b),
      ∃ U : AmbientAction A.model (A.source ▸ K.raw k.val.1 k.val.2.val) Q,
        let D := AtRepresentative.site (A := A) (y := k.val) (s := tag k.val.1) Q b hb U
        let Z := R.child (y := k.val) Q b hb U
        Z.B.read k.val.2.val.mu = Z.B.frame.T.conorm Z.epsilon ∧
        ∃ (d : D.Direction) (I : D.Diagrams d),
          Set.range I.C.first.pair = P.first h ∧
          (∀ r, r ∈ Set.range I.C.second.pair ↔
            (Z.chart.c.e.inv ≫ r.1, r.2 ≫ Z.chart.c.e.hom) ∈ Z.roots) ∧
          (∃ (G B : Pinned F) (T : Triple G B) (W : I.Selection T), I.Realizes T W) ∧
          (∀ {G B : Pinned F} (T : Triple G B) (W : I.Selection T), I.Realizes T W) ∧
          ∀ (M : Presentations.{u}) (r : M.Row V) (W : I.Selection r.T), I.Realizes r.T W

end Langlands.Stabilization.Descent
