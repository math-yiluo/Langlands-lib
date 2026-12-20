import Langlands.Endoscopy.Weighted.EllipticRootFamily

/-! # Centre geometry of the two complete root families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u
variable {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : EllipticRootBase D K B Γ E}

namespace EllipticRootFamily
variable (F : EllipticRootFamily S)

/-- Fixed-centre and direction identities for the actual rows. -/
structure Geometry : Prop where
  kernel : IsTorusKernel D S.X.fixedM
  pre : ∀ L, IsLeviCenterPair K S.R.fixed (F.bar L).G.fixed
  ad : ∀ L, (F.bar L).Y.StandardLevis
  epsilon : ∀ q l, IsLeviCenterPair D S.Mε.fixed (F.eps q l).G.fixed
  ambient : F.diagram.aG.map S.h.toLinearMap = torusDirections D S.X.fixedG
  levi : F.diagram.aM.map S.h.toLinearMap = torusDirections D S.X.M'
  induced : ∀ q, (F.diagram.aGs q).map S.h.toLinearMap = torusDirections D (S.X.induced q)
  base : S.aR.map S.h.toLinearMap = torusDirections D S.Mε.fixed
  eps : ∀ q l, (F.diagram.aε q l).map S.h.toLinearMap = torusDirections D (F.eps q l).G.fixed
  bar : ∀ L, ((F.diagram.aL L).map S.h.toLinearMap).map
    (restrictDirections (D := D) (B := K) S.i) = torusDirections K (F.bar L).G.fixed
  restrictL : ∀ L, (torusDirections K (F.bar L).G.fixed).map
    (restrictDirections (D := K) (B := B) S.j) = torusDirections B (F.bar L).Y.fixedG

/-- The two stages of the projection to the barred Levi. -/
def projection (g : F.Geometry) (L : S.Bar) : BarredProjection D K B where
  i := S.i
  j := S.j
  F := S.X.fixedM
  R := S.R.fixed
  L := (F.bar L).G.fixed
  Rad := (F.bar L).Y.fixedM
  Lad := (F.bar L).Y.fixedG
  kernel := g.kernel
  levi := g.pre L
  leviAd := (g.ad L).original
  restrictR := (F.bar L).restrictR
  restrictL := g.restrictL L

/-- Use the given groups, actions and maps without changing coordinates. -/
def geometry (g : F.Geometry) : EllipticCenterGeometry D K B Γ F.diagram where
  twisted := S.P
  barred L := (F.bar L).P
  twistedData := S.twisted
  ordinary L := (F.bar L).ordinary
  twistedLevis := S.levis
  barredLevis := g.ad
  Mε := S.Mε
  Lε q l := (F.eps q l).G
  inLevi := S.subsystem
  inAmbient q l := (F.eps q l).subsystem
  epsilonLevis := g.epsilon
  i := S.i
  j := S.j
  projection := F.projection g
  first _ := rfl
  second _ := rfl
  proj _ := rfl
  source _ := rfl
  targetR _ := rfl
  targetL _ := rfl
  h := S.h.toLinearMap
  injective := S.h.injective
  ambient := g.ambient
  levi := g.levi
  induced := g.induced
  epsilonBase := g.base
  epsilon := g.eps
  barredBase _ := by change (S.aR.map S.h.toLinearMap).map _ = _; rw [g.base]; exact S.restrictR
  barredSpace := g.bar

/-- All relative Levis and all the finite parameter sets used for summation. -/
structure Indices [FiniteDimensional ℝ E] : Prop where
  bar : ∀ L J, (∃ L' : S.Bar, L'.roots = J) ↔
    IsSubtorusCentralizer B (F.bar L).Y.fixedM B.datum.coroot J
  eps : ∀ q J, (∃ l : S.Eps q, l.roots = J) ↔ IsSubtorusCentralizer S.Mε.datum
    (LocalDuality.pinnedFixedCentre S.Mε.datum S.Mε.action) (S.first q) J
  levis : Finite S.Bar
  epsilon : ∀ q, Finite (S.Eps q)
  twisted : Finite S.X.inducedElliptic
  barred : ∀ L, Finite (F.bar L).Y.inducedElliptic
  I : Finite F.diagram.I
  J : Finite F.diagram.J
  common : Finite F.diagram.Common

end EllipticRootFamily

/-- Realization of the centre geometry and completeness of both index sets. -/
def RootFamilyGeometryStatement (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ]
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (S : EllipticRootBase D K B Γ E) (F : EllipticRootFamily S), F.Geometry ∧ F.Indices

end Langlands.Endoscopy.Weighted
