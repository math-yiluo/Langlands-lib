import Langlands.Stabilization.Descent.DescentDualNorms
import Langlands.Stabilization.Descent.DescentMaximalFibre
import Langlands.Stabilization.Descent.DescentSourceMarking
import Langlands.Stabilization.Descent.DescentMaximal
import Langlands.Stabilization.Descent.NonstandardProfiles

/-! # The endoscopic datum of a saturated descent component -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Langlands.Global StableParameters DescentRefinement DescentGeometry DescentDualDatum
open DescentMaximalFibre DescentRank DescentStrict PrenormParameters
open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound Endoscopy.Parameter
open Elliptic TwistedElliptic

universe u

namespace DescentSaturatedDatum

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {E : Expansion.{u} F V} (K : E.Torus) (p : Pair E.C)
  (D₀ : (E.S.input E.i).X.Datum) (y : K.Triple p) {G B : Pinned F} (T : Triple G B)

/-- The actual parameter lift, geometric row and matrix position for a summand. -/
structure Incidence where
  W : Row (E.P.data E.i) p T
  raw : W.raw = K.raw y.1 y.2.val
  realized : W.Realized
  j : E.family.J
  index : K.q y.1 = .inl j
  N : W.frame.T.MatrixTwist (E.S.input E.i).X.L.n
  pinned : PinnedLift D₀ N
  s : TorusDualPoints W.frame.T.choice
  x : ComplexGL (E.S.input E.i).X.L.n
  position : Represents (E.family.datum j) N W.s s x

variable {K p D₀ y T}

/-- The source marking and the dual conjugator at the same row. -/
def Identified (A : Incidence K p D₀ y T) : Prop :=
  Marked p ∧ Marked A.W.raw ∧ FixedOrigin E.C p.mu ∧
  Norms A.W.frame.T A.W.s ∧ FullExtension D₀ ∧
  (∃ t : TorusDualPoints A.W.frame.T.choice, A.s = t / A.W.frame.T.dualTwist t ∧
    (E.family.datum A.j).IsEquivalence D₀ ((A.N.j t)⁻¹ * A.x)) ∧
  Subsingleton (E.family.datum A.j).datum.Out ∧ Over K p D₀ y

/-- The cycle is quantified before the saturation test. -/
def Components (A : Incidence K p D₀ y T) (z₀ : K.Triple p) : Prop :=
  ∀ (i : Vertex B) (k : Kind), Profile (scales T i) k → 0 < k.cost →
    ∀ D : Cycle A.W i, D.Valid →
      Fits k D.R.host D.R.copies ∧ D.R.total ≤ (E.S.input E.i).X.dimSC ∧
      (D.R.Saturated k (E.S.input E.i).X.dimSC → Identified A ∧ y = z₀) ∧
      (y ≠ z₀ → ¬ D.R.Saturated k (E.S.input E.i).X.dimSC)

end DescentSaturatedDatum

open DescentSaturatedDatum

/-- Saturation singles out the distinguished triple. On its complement the same
profiles and valid cycles furnish the hypotheses of the strict cost bound. -/
def DescentSaturatedDatumStatement : Prop :=
  NonstandardProfilesStatement → DescentCyclesStatement → DescentFitsStatement →
  DescentSourceMarkingStatement → ParticularCentreStatement → DescentSourceNormStatement →
  DescentSourceTransportStatement → DescentDualNormsStatement → DescentDualDatumStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} (K : E.Torus) (p : Pair E.C)
    (D₀ : (E.S.input E.i).X.Datum) (z₀ : K.Triple p),
    (E.S.input E.i).X.Particular → Count K p D₀ z₀ →
    ∀ (y : K.Triple p) {G B : Pinned F} (T : Triple G B) (A : Incidence K p D₀ y T),
      Components A z₀ ∧ (y ≠ z₀ → DescentMaximal.Nonsaturated (E.S.input E.i).X.dimSC T)

end Langlands.Stabilization.Descent
