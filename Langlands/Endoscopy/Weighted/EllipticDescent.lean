import Langlands.Endoscopy.Weighted.NonstandardCentralizers
import Langlands.Endoscopy.Weighted.PlacedDescentCoefficient

/-! # The common elliptic parameters and the coefficient calculation through (20) -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u v w
variable {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ]
  {E : Type u} {Λ : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ}
  {C : EllipticCenterGeometry D K B Γ X}

namespace EllipticCenterGeometry
variable (C)

abbrev epsilonGroup (x : X.Common) := C.Lε x.val.1 (X.forward x.val.1 x.val.2)

abbrev barredGroup (x : X.Common) :=
  (C.barred x.val.2).Gs ((X.proj x.val.2).project x.val.1)

end EllipticCenterGeometry

/-- The diagram on the two selected Levis. The coroot images specify the
simply connected covers and their Levi subgroups in common coordinates. -/
structure SelectedLeviDiagram (N : NonstandardCentralizers C) (x : X.Common) where
  A : BasedDatum.{0,0,0}
  F : BasedDatum.{0,0,0}
  T : DiagramTorusMaps D C.Mε.datum B A F
  quotient : T.π = C.Mε.placement.characters
  projection : T.f = C.f
  twist : T.θ = C.twisted.θ.val
  data : DiagramLeviData T Γ (X.aR.map N.r)
  u : (C.epsilonGroup x).datum.Y ≃+ C.Mε.datum.Y
  v : (C.barredGroup x).datum.Y ≃+ B.Y
  v₀ : (C.barred x.val.2).M'.datum.Y ≃+ B.Y
  common : ∀ y, u ((C.epsilonGroup x).placement.characters y) = T.π y
  barred : ∀ y, v ((C.barredGroup x).placement.characters y) = y
  barredLevi : ∀ y, v₀ ((C.barred x.val.2).M'.placement.characters y) = y
  actionL : ∀ γ y, u (((C.epsilonGroup x).action γ).val.coweightEquiv.symm y) =
    (C.Mε.action γ).val.coweightEquiv.symm (u y)
  actionH : ∀ γ y, T.π (T.f (v (((C.barredGroup x).action γ).val.coweightEquiv.symm y))) =
    (C.Mε.action γ).val.coweightEquiv.symm (T.π (T.f (v y)))
  action₁ : ∀ γ y, T.e₁ ((data.first γ).coweightEquiv.symm y) =
    (C.Mε.action γ).val.coweightEquiv.symm (T.e₁ y)
  action₂ : ∀ γ y, T.e₂ ((data.second γ).coweightEquiv.symm y) =
    v (((C.barredGroup x).action γ).val.coweightEquiv.symm (v.symm (T.e₂ y)))
  levi₁ : T.e₁ '' (A.datum.coroot '' T.firstLevi (X.aR.map N.r)) =
    Set.range C.Mε.datum.datum.coroot
  levi₂ : T.e₂ '' (F.datum.coroot '' T.secondLevi (X.aR.map N.r)) =
    v₀ '' Set.range (C.barred x.val.2).M'.datum.datum.coroot
  cover₁ : u '' Set.range (C.epsilonGroup x).datum.datum.coroot = T.e₁ '' Set.range A.datum.coroot
  cover₂ : v '' Set.range (C.barredGroup x).datum.datum.coroot = T.e₂ '' Set.range F.datum.coroot

namespace SelectedLeviDiagram
variable {N : NonstandardCentralizers C} {x : X.Common} (Q : SelectedLeviDiagram N x)

/-- The precise data on which the two integral character images are evaluated. -/
abbrev CorootData (W : DiagramLeviTransfer Q.data) :=
  DescentCorootData C.Mε.placement (C.epsilonGroup x).placement (C.barredGroup x).placement
    C.Mε.action (C.epsilonGroup x).action (C.barredGroup x).action C.f W.M

/-- The two coefficients in (16), their factorizations and the annihilator
and matching inputs for the index ratio in (20). -/
def Coefficients (P : FixedCenterDiagram (DualTorus D) (DualTorus B)) : Prop :=
  let d := X.dI x.val.2
  let l := X.forward x.val.1 x.val.2
  d = X.dJ x.val.1 l ∧
  P.cI d = d * ((X.barred x.val.2).coefficient (X.eI x).2.val : ℝ) /
    (Nat.card {y : X.Common // X.eI y = X.eI x} : ℝ) ∧
  P.cJ d = (X.twisted.coefficient (X.eJ x).1 : ℝ) *
    stableDescentCoeff (X.dJ x.val.1 l) (X.twisted.induced x.val.1) X.twisted.M' (C.Z x.val.1 l) ∧
  P.Gs.relIndex (P.Lε ⊓ P.M') ≠ 0 ∧
  P.cI d = d * (P.U.relIndex P.A : ℝ)⁻¹ * P.commonFactor ∧
  P.cJ d = d * (P.U.relIndex P.B : ℝ)⁻¹ * P.commonFactor ∧
  P.cI d / P.cJ d = (P.U.relIndex P.A : ℝ)⁻¹ * P.U.relIndex P.B ∧
  ∃ (W : DiagramLeviTransfer Q.data) (c : Q.CorootData W),
    c.u = Q.u ∧ c.v = Q.v ∧ c.e₁ = Q.T.e₁ ∧ c.e₂ = Q.T.e₂ ∧
    DescentCoefficientInputs c P d

end SelectedLeviDiagram

/-- The change of parameters, the two real splittings, the three projections,
and the per-parameter coefficient and lattice conclusions through (20). -/
def EllipticDescentStatement (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ]
    (E : Type u) (Λ : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ)
    (C : EllipticCenterGeometry D K B Γ X) (N : NonstandardCentralizers C)
    (Q : ∀ x : X.Common, SelectedLeviDiagram N x),
    Function.Bijective X.eJ ∧ Function.Surjective X.eI ∧
    (∀ p : X.I, Nat.card {x : X.Common // X.eI x = p} = (X.proj p.1).fiberIndex ∧
      (X.proj p.1).fiberIndex ≠ 0) ∧
    (∀ L, X.dI L ≠ 0 ↔ EllipticDiagram.Splits X.aR X.aG X.aM (X.aL L)) ∧
    (∀ q l, X.dJ q l ≠ 0 ↔ EllipticDiagram.Splits X.aR (X.aGs q) X.aM (X.aε q l)) ∧
    (∀ L, X.dI L ≠ 0 → (C.projection L).Surjections) ∧
    (∀ x : X.Common, X.dI x.val.2 = X.dJ x.val.1 (X.forward x.val.1 x.val.2)) ∧
    (∃ P : X.Common → FixedCenterDiagram (DualTorus D) (DualTorus B),
      ∀ x, C.Realizes x (P x) ∧ (Q x).Coefficients (P x))

end Langlands.Endoscopy.Weighted
