import Langlands.Stabilization.Descent.DescentAmbientAction
import Langlands.Stabilization.Descent.DescentAmbientPin
import Langlands.Stabilization.Descent.DescentFoldCovers
import Langlands.Stabilization.Descent.NonstandardProfiles
import Langlands.Stabilization.Descent.ParticularLiftComparison
import Langlands.Stabilization.Descent.DescentTriples

/-! # Reading the two pinned systems at an admissible summand -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients StableParameters TwistedElliptic GeometricRoot
open DescentRefinement ParticularLift Endoscopy.Weighted Endoscopy.Nonstandard Nonstandard
open Langlands.Stabilization.Descent.Nonstandard.Bound

universe u

namespace DescentGeometry

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {E : Expansion.{u} F V}
  {K : E.Torus} {p : Pair E.C} {G B H J : Pinned F}

/-- All coordinates used before choosing either derived cover. The action
uses the raw image of this very child pair. -/
structure Site (K : E.Torus) (p : Pair E.C) (y : K.Triple p) where
  A : Framed (E.S.input E.i).X E.C
  Q : A.frame.T.Geom
  base : Q.P.Base
  stable : StableBase A.frame Q base
  s : Multiplicative (Adelic.X A.frame.T.R.Tsc) →* ℂˣ
  U : AmbientAction A.model (A.source ▸ K.raw y.1 y.2.val) Q

namespace Site

variable {y : K.Triple p} (D : Site K p y)

abbrev S := D.A.frame.T

def fold : Fold D.S := ⟨D.Q, D.A.read p.mu, D.s⟩

/-- Galois acts on both signed systems by the same corrected action on
absolute roots, before choosing lifts through the twist orbits. -/
structure Reads (C : Fold.Diagram D.S H J) : Prop where
  first : IsQuasiSplit H.group
  second : IsQuasiSplit J.group
  chamber₁ : H.RationalChamber
  chamber₂ : J.RationalChamber
  systems : C.Systems D.fold
  left : ∀ σ i a, a ∈ D.fold.left → C.first.pair i = a.prePair →
    C.first.pair ((H.pin.galoisAction σ).indexEquiv i) = (D.U.gal σ a).prePair
  right : ∀ σ i a, a ∈ D.fold.right → C.second.pair i = a.endoPair →
    C.second.pair ((J.pin.galoisAction σ).indexEquiv i) = (D.U.gal σ a).endoPair

/-- Keep the raw map, framed source and action definitionally fixed. -/
def row (T : Triple G B) (t : D.S.Points) (a b : B.datum.I → D.S.OrbitRoot) :
    Row (E.P.data E.i) p T where
  chart := D.A.chart
  frame := D.A.frame
  inner := D.A.inner
  model := D.A.model
  source := D.A.source
  raw := K.raw y.1 y.2.val
  t := t
  s := D.s
  geom := D.Q
  base := D.base
  gal := D.U.gal
  ambient := a
  partner := b

/-- The numerical profile at each component reads the multipliers on
its two absolute lifts. -/
def Profiles (T : Triple G B) (a b : B.datum.I → D.S.OrbitRoot) : Prop :=
  let m := fun (i : Vertex B) (j : component i) =>
    (Fold.multiplier (a j.val.val) (b j.val.val) : ℚ)
  (∀ i, scales T i = m i) ∧ ∃ k : Vertex B → Kind,
    (∀ i, Profile (m i) (k i)) ∧ Describes T k degree ∧
      inductionBound T = Finset.univ.sup fun i => degree i * (k i).cost

end Site
end DescentGeometry

open DescentGeometry

/-- The projection constructs a unique triple and reads a row on any
supplied triple having this projection, without changing the summand. -/
def DescentRowAssemblyStatement : Prop :=
  DescentAmbientPinStatement → DescentRootFoldingStatement → DescentFoldCoversStatement →
  NonstandardProfilesStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {E : Expansion.{u} F V}
    {K : E.Torus} {p : Pair E.C} {y : K.Triple p} (D : Site K p y)
    {H J G B : Pinned F} (C : Fold.Diagram D.S H J), D.Reads C →
    ∀ (X : DiagramDerivedCover G H) (Y : DiagramDerivedCover B J),
      CoverIsogeny.Based X → CoverIsogeny.Based Y →
      (∃! T : Triple G B, C.Square X Y T) ∧
      ∀ T : Triple G B, C.Square X Y T → ∃ t a b,
        C.Lifts D.fold X Y T a b ∧ (D.row T t a b).Realized ∧ D.Profiles T a b

end Langlands.Stabilization.Descent
