import Langlands.Endoscopy.Weighted.BarredProjection
import Langlands.Endoscopy.Weighted.CommonDescent
import Langlands.Endoscopy.Weighted.DualTorusPlacement
import Langlands.Endoscopy.Weighted.EllipticLiftCenters
import Langlands.Endoscopy.Weighted.LeviCentralizerSpaces

/-! # The fixed centre diagram at a common elliptic parameter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u v w
variable {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E : Type u} {Λ : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Underlying torus placement of a dual group with a group embedding. -/
def PlacedDual.onTorusData (A : PlacedDual D Γ) : TorusPlacedDual D Γ :=
  ⟨A.datum, A.placement.toTorusPlacement, A.action⟩

/-- Dual groups, actions, projections and the real coordinates of (4).
`K` and `B` refer to the barred group before and after passing to the
adjoint quotient on the dual side. -/
structure EllipticCenterGeometry (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ]
    (X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ) where
  twisted : PlacedInduction D Γ X.twisted
  barred : ∀ L, PlacedInduction B Γ (X.barred L)
  twistedData : twisted.Twisted
  ordinary : ∀ L, (barred L).Ordinary
  twistedLevis : X.twisted.StandardLevis
  barredLevis : ∀ L, (X.barred L).StandardLevis
  Mε : TorusPlacedDual D Γ
  Lε : ∀ q, X.Epsilon q → TorusPlacedDual D Γ
  inLevi : twisted.M'.onTorusData.CorootSubsystem Mε
  inAmbient : ∀ q l, (twisted.Gs q).onTorusData.CorootSubsystem (Lε q l)
  epsilonLevis : ∀ q l, IsLeviCenterPair D Mε.fixed (Lε q l).fixed
  i : K.Y →+ D.Y
  j : B.Y →+ K.Y
  projection : Λ → BarredProjection D K B
  first : ∀ L, (projection L).i = i
  second : ∀ L, (projection L).j = j
  proj : ∀ L, (X.proj L).τ = (projection L).τad
  source : ∀ L, (projection L).F = X.twisted.fixedM
  targetR : ∀ L, (projection L).Rad = (X.barred L).fixedM
  targetL : ∀ L, (projection L).Lad = (X.barred L).fixedG
  h : E →ₗ[ℝ] DualDirections D
  injective : Function.Injective h
  ambient : X.aG.map h = torusDirections D X.twisted.fixedG
  levi : X.aM.map h = torusDirections D X.twisted.M'
  induced : ∀ q, (X.aGs q).map h = torusDirections D (X.twisted.induced q)
  epsilonBase : X.aR.map h = torusDirections D Mε.fixed
  epsilon : ∀ q l, (X.aε q l).map h = torusDirections D (Lε q l).fixed
  barredBase : ∀ L, (X.aR.map h).map (restrictDirections (D := D) (B := K) i) =
    torusDirections K (projection L).R
  barredSpace : ∀ L, ((X.aL L).map h).map (restrictDirections (D := D) (B := K) i) =
    torusDirections K (projection L).L

namespace EllipticCenterGeometry
variable {X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ}
    (C : EllipticCenterGeometry D K B Γ X)

/-- Character map of the composite projection. -/
def f : B.Y →+ D.Y := C.i.comp C.j

def a : E →ₗ[ℝ] DualDirections B := (restrictDirections (D := D) (B := B) C.f).comp C.h

def Z (q : X.twisted.toLiftCoset.Lift) (l : X.Epsilon q) := (C.Lε q l).fixed

/-- All the identifications needed for (16) and the connected centres of (17)–(20). -/
structure Realizes [FiniteDimensional ℝ E] (x : X.Common)
    (P : FixedCenterDiagram (DualTorus D) (DualTorus B)) : Prop where
  centers : X.RealizesCenters C.Z x P
  projection : P.τ = dualProjection C.f
  theta : P.thetaTorus = dualNeutral D (twistFixed D C.twisted.θ)
  epsilon : P.Mε = C.Mε.fixed
  V : P.V = dualNeutral D P.M'
  T₀ : P.T₀ = dualNeutral D P.Mε
  U : P.U = dualNeutral D P.Lε
  finiteV : P.V.relIndex P.M' ≠ 0
  finiteU : P.U.relIndex P.Lε ≠ 0

end EllipticCenterGeometry

/-- Obtain the conditions for (13) and (14), the surjections (15), and a
fixed centre diagram at every contributing pair, including (18). -/
def EllipticCenterGeometryStatement (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ]
    (E : Type u) (Λ : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ)
    (C : EllipticCenterGeometry D K B Γ X), LeviCentralizerSpaces X C.a →
    X.Compatible ∧ X.CenterProduct ∧
    (∀ L, X.dI L ≠ 0 → (C.projection L).Surjections) ∧
    ∃ P : X.Common → FixedCenterDiagram (DualTorus D) (DualTorus B),
      ∀ x, C.Realizes x (P x)

end Langlands.Endoscopy.Weighted
