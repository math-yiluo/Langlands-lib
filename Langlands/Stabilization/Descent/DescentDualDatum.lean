import Langlands.Stabilization.Descent.GeometricCoefficients
import Langlands.Stabilization.TwistedElliptic.MatrixTwist

/-! # The dual norm criterion at the maximal datum in MW III.6.2 -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 2200000
open CategoryTheory Multiplicative

namespace Langlands.Stabilization.Descent

open GeometricCoefficients TwistedElliptic TwistedElliptic.GeometricRoot
open Elliptic Endoscopy.Data Endoscopy.Parameter

namespace DescentDualDatum

variable {F : Type} [Field F] [NumberField F] {X : Triplet F}
  {L : QuasiSplitChart F} (T : EndoscopicTorus L)

/-- Dual points of the torus in the simply connected resolution. -/
abbrev Point := Multiplicative (Adelic.X T.R.Tsc) →* ℂˣ

/-- The orbit length is the minimal period of the individual absolute root. -/
def Norms (s : Point T) : Prop :=
  ∀ a : T.OrbitRoot, s (ofAdd a.toRoot.corootSum) = 1

variable {T}

/-- The dual coordinates at the pinned lift of the distinguished datum. -/
structure PinnedLift (D₀ : X.Datum) (M : T.MatrixTwist X.L.n) : Prop where
  sc : GroupScheme.IsSimplyConnected L.group
  torus : IsDualEmbedding T.choice X.base.galoisL M.j
  pinned : D₀.datum.s = M.lift
  connected : IsPreconnected {g | g ∈ X.L.dual ∧ M.lift * g = g * M.lift}

/-- The matrix of the chosen global representative in torus position.
The element on the resolution is its pullback along the covering map. -/
def Represents (D : X.Datum) (M : T.MatrixTwist X.L.n) (s : Point T)
    (z : TorusDualPoints T.choice) (x : ComplexGL X.L.n) : Prop :=
  x ∈ X.L.dual ∧ x * D.datum.s * x⁻¹ = M.j z * M.lift ∧
    ∀ y : Adelic.X T.R.Tsc, s (ofAdd y) = z (ofAdd (y ≫ geomTorusMap T.R.r))

/-- The whole Weil extension in the ambient matrix model. -/
def FullExtension (D₀ : X.Datum) : Prop :=
  ∀ g : ComplexGL X.L.n × X.base.W, g ∈ D₀.datum.group ↔
    g ∈ X.L.group ∧ D₀.datum.s * g.1 = g.1 * D₀.datum.s

end DescentDualDatum

open DescentDualDatum

/-- A torus coboundary conjugates the element and the entire global datum.
The chosen family representative may have required a preceding conjugation. -/
def DescentDualDatumStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : Triplet F}
    {L : QuasiSplitChart F} {T : EndoscopicTorus L} (D₀ : X.Datum)
    (M : T.MatrixTwist X.L.n), PinnedLift D₀ M →
    center X.L.toMatrixLGroup = ⊥ ∧ FullExtension D₀ ∧ Subsingleton D₀.datum.Out ∧
    ∀ (D : X.Datum) (s : Point T) (z : TorusDualPoints T.choice) (x : ComplexGL X.L.n),
      Represents D M s z x → Norms T s →
      ∃ t : TorusDualPoints T.choice, z = t / T.dualTwist t ∧
        D.IsEquivalence D₀ ((M.j t)⁻¹ * x) ∧ Subsingleton D.datum.Out

end Langlands.Stabilization.Descent
