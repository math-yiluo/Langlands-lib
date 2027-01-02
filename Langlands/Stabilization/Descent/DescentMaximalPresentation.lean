import Langlands.Stabilization.Descent.DescentSaturatedDatum
import Langlands.Stabilization.Descent.DescentFoldCovers
import Langlands.Stabilization.Descent.NonstandardRescaling

/-! # Identifying the triple on the distinguished derived covers -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Langlands.Global StableParameters DescentRefinement DescentGeometry
open DescentSaturatedDatum DescentDualDatum DescentStrict
open Endoscopy.Weighted Endoscopy.Nonstandard Nonstandard Nonstandard.Bound
open TwistedElliptic GeometricRoot

universe u

namespace DescentMaximalPresentation

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {E : Expansion.{u} F V} {K : E.Torus} {p : Pair E.C} {D₀ : (E.S.input E.i).X.Datum}
  {y : K.Triple p} {G B : Pinned F} {U : Triple G B} (A : Incidence K p D₀ y U)

def original : Fold A.W.frame.T := ⟨A.W.geom, A.W.pair.mu, A.W.s⟩

/-- Retain the source point and set the dual coefficient to one. -/
def pinned : Fold A.W.frame.T := ⟨A.W.geom, A.W.pair.mu, 1⟩

/-- Downstairs placements and the root identifications of the actual row. -/
structure Covers where
  H : Pinned F
  J : Pinned F
  first : GroupScheme.IsQuasiSplit H.group
  second : GroupScheme.IsQuasiSplit J.group
  rational₁ : H.RationalChamber
  rational₂ : J.RationalChamber
  C : Fold.Diagram A.W.frame.T H J
  systems : C.Systems (original A)
  X : DiagramDerivedCover G H
  Y : DiagramDerivedCover B J
  based₁ : CoverIsogeny.Based X
  based₂ : CoverIsogeny.Based Y
  left : ∀ i, C.first.pair (X.index (U.τ i)) = (A.W.ambient i).prePair
  right : ∀ i, C.second.pair (Y.index i) = (A.W.partner i).endoPair

variable {A} (Z : Covers A) {G' B' : Pinned F} (T : Triple G' B')

/-- Identification of the chosen groups over the downstairs groups, and the
root labels and scale normalization of the chosen presentation at the unit. -/
structure Selection where
  X : DiagramDerivedCover G' Z.H
  Y : DiagramDerivedCover B' Z.J
  based₁ : CoverIsogeny.Based X
  based₂ : CoverIsogeny.Based Y
  a : TorusPairIso G G'
  b : TorusPairIso B B'
  group₁ : a.groupIso.hom ≫ X.π = Z.X.π
  group₂ : b.groupIso.hom ≫ Y.π = Z.Y.π
  push₁ : ∀ t, X.e (a.push t) = Z.X.e t
  push₂ : ∀ t, Y.e (b.push t) = Z.Y.e t
  c : ℚ
  positive : 0 < c
  labels : ∀ i, ∃ l ∈ (pinned A).left, ∃ r ∈ (pinned A).right, Fold.Matched l r ∧
    Z.C.first.pair (X.index (T.τ i)) = l.prePair ∧ Z.C.second.pair (Y.index i) = r.endoPair ∧
    c * T.b i = Fold.multiplier l r

/-- Equality of the two systems and the projection on the actual covers. -/
structure DescentAtUnit : Prop where
  left : (original A).left = (pinned A).left
  right : (original A).right = (pinned A).right
  systems : Z.C.Systems (pinned A)
  lifts : Z.C.Lifts (pinned A) Z.X Z.Y U A.W.ambient A.W.partner
  square : Z.C.Square Z.X Z.Y U
  unique : ∀ T' : Triple G B, Z.C.Square Z.X Z.Y T' → U = T'

variable {Z T}

/-- The comparison uses the specified maps on both simply connected groups. -/
def Compared (S : Selection Z T) : Prop :=
  (∀ t, S.b.push.baseChange ℤ ℚ _ _ (U.j.push t) =
    S.c • T.j.push (S.a.push.baseChange ℤ ℚ _ _ t)) ∧
  U.ScaleSquare T S.c ∧ U.MWEquivalent T ∧
  ∃! T' : Triple G' B',
    Z.C.Square S.X S.Y T' ∧ Scaled T T' S.c ∧ (S.c = 1 → T' = T)

end DescentMaximalPresentation

open DescentMaximalPresentation

/-- At saturation the same torus projections give the distinguished triple.
The comparison on the selected groups allows the positive normalization of III.6.1. -/
def DescentMaximalPresentationStatement : Prop :=
  NonstandardRescalingStatement → DescentFoldCoversStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} {K : E.Torus} {p : Pair E.C} {D₀ : (E.S.input E.i).X.Datum}
    {y : K.Triple p} {G B : Pinned F} {U : Triple G B}
    (A : Incidence K p D₀ y U) (Z : Covers A),
    (Norms A.W.frame.T A.W.s →
      DescentAtUnit Z ∧ ∀ {G' B' : Pinned F} (T : Triple G' B') (S : Selection Z T), Compared S) ∧
    ∀ (z₀ : K.Triple p), Components A z₀ →
    ∀ (i : Vertex B) (k : Kind), Profile (scales U i) k → 0 < k.cost →
    ∀ D : Cycle A.W i, D.Valid → D.R.Saturated k (E.S.input E.i).X.dimSC →
      y = z₀ ∧ Identified A ∧ DescentAtUnit Z ∧
      ∀ {G' B' : Pinned F} (T : Triple G' B') (S : Selection Z T), Compared S

end Langlands.Stabilization.Descent
