import Langlands.Stabilization.Descent.DescentInnerFactors
import Langlands.Stabilization.Descent.DescentInnerCharts
import Langlands.Stabilization.Descent.DescentInnerTransport
import Langlands.Stabilization.Descent.DescentEndpointApplication

/-! # The identity comparison at the selected inner summand -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
open scoped Classical
namespace Langlands.Stabilization.Descent

open Global StableParameters DescentRefinement DescentGeometry DescentEndpoint
open Endoscopy.Weighted Endoscopy.Nonstandard Nonstandard

universe u

namespace DescentInner

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {E : Expansion.{u} F V} {K : E.Torus} {p : Pair E.C} {y : K.Triple p}
  {G B H A : Pinned F}

/-- The two covering maps and the common model chosen at this summand,
before either of the two test representatives is specified. -/
structure Choice (J : CommonCharts.{u}) (N : Presentations.{u}) (D : Site K p y)
    (C : Fold.Diagram D.S H A) (X : DiagramDerivedCover G H) (Y : DiagramDerivedCover B A)
    (T : Triple G B) where
  unit : ∀ i, T.b i = 1
  a : Identification T
  Z : DiagramDerivedCover G A
  pull : a.Pulls Y Z
  based : CoverIsogeny.Based Z
  U : Triple G G
  square : C.Square X Z U
  fixed : ∀ z, U.j.push z = z
  lifts : ∃ t i j, C.Lifts D.fold X Z U i j ∧ (D.row U t i j).Realized
  good : GoodPlaces U V
  uses : J.uses U V
  selected : N.atTriple F G G U V good = (J.common U V good uses fixed).presentation
  specializes : a.Specializes (J.common U V good uses fixed)
  preserves : a.Preserves (J.common U V good uses fixed) specializes

namespace Choice

variable {J : CommonCharts.{u}} {N : Presentations.{u}} {D : Site K p y}
  {C : Fold.Diagram D.S H A} {X : DiagramDerivedCover G H} {Y : DiagramDerivedCover B A}
  {T : Triple G B} (W : Choice J N D C X Y T)

abbrev common := J.common W.U V W.good W.uses W.fixed

abbrev raw := W.a.raw W.common W.specializes

/-- The actual term to use in both covering formulas. -/
def row (x : Pairs W.raw) : N.Row V :=
  toRow N W.good W.selected (W.a.transport W.common W.specializes x)

/-- Evidence at the chosen parent pair and both original measured values. -/
def Laws : Prop :=
  ∀ x : Pairs W.raw, let r := W.row x
    J.uses r.T V ∧ Identity r.T ∧ Evidence J (E.P.data E.i) p r.T ∧ Diagonal r.model ∧
    HEq r.tests.val x.val ∧ r.first = W.raw.C.value W.raw.D.dg x.val.1 ∧
      r.second = W.raw.E.value W.raw.D.dh x.val.2

end Choice
end DescentInner

open DescentInner

/-- Realize the inner branch of the endpoint at any given occurrence.
The selection is simultaneous and the good set is that of the raw square. -/
def DescentInnerRowsStatement : Prop :=
  DescentAmbientPinStatement → DescentRootFoldingStatement → DescentFoldCoversStatement →
  NonstandardProfilesStatement → DescentRowAssemblyStatement.{u} →
  DescentInnerFactorsStatement → DescentInnerCoversStatement → DescentInnerTransportStatement.{u} →
  ∀ (h : DescentInnerChartsStatement.{u}) (M : Measurements.{u}) (N : Presentations.{u}),
    (charts h M).Realizes N →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
      {E : Expansion.{u} F V} {K : E.Torus} {p : Pair E.C} {y : K.Triple p}
      (D : Site K p y) {H A G B : Pinned F} (C : Fold.Diagram D.S H A),
      (E.S.input E.i).X.QuasiSplitInner → D.Reads C →
      ∀ (X : DiagramDerivedCover G H) (Y : DiagramDerivedCover B A) (T : Triple G B),
        CoverIsogeny.Based X → CoverIsogeny.Based Y → C.Square X Y T → GoodPlaces T V →
        ∃ W : Choice (charts h M) N D C X Y T, W.Laws

end Langlands.Stabilization.Descent
