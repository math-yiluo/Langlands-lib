import Langlands.Endoscopy.Weighted.PinnedRootCovers

/-! # Common elliptic parameters and coefficients for the pinned families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u
variable {k Γ : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
  {D K B : BasedDatum.{0,0,0}}
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : EllipticRootBase D K B Γ E} {F : EllipticRootFamily S} {π : UnramifiedQuotient k Γ}

namespace EllipticRootFamily.Pinnings
variable {p : F.Pinnings π}

/-- The initial Levi centralizers, first chamber and action identifications
in the charts of the given covers. -/
def Adapted (Q : ∀ x, p.CoverAt x) : Prop :=
  ∀ x r, ((Q x).covers r).BaseLevis

/-- The change of parameters on the complete index sets. -/
structure Parameters (F : EllipticRootFamily S) : Prop where
  indices : F.Indices
  compatible : F.diagram.Compatible
  product : F.diagram.CenterProduct
  epsilon : Function.Bijective F.diagram.eJ
  barred : Function.Surjective F.diagram.eI
  fibers : ∀ t : F.diagram.I,
    Nat.card {x : F.diagram.Common // F.diagram.eI x = t} = (F.proj t.1).fiberIndex ∧
    (F.proj t.1).fiberIndex ≠ 0
  splitI : ∀ L, F.diagram.dI L ≠ 0 ↔ EllipticDiagram.Splits S.aR F.diagram.aG
    F.diagram.aM (F.diagram.aL L)
  splitJ : ∀ q l, F.diagram.dJ q l ≠ 0 ↔ EllipticDiagram.Splits S.aR (F.diagram.aGs q)
    F.diagram.aM (F.diagram.aε q l)
  jacobian : ∀ x : F.diagram.Common,
    F.diagram.dI x.val.2 = F.diagram.dJ x.val.1 (S.forward x.val.1 x.val.2)

/-- Realizations of the two centralizer operations, the selected transfers,
the fixed-centre calculation and its integral character data. -/
structure Descent (Q : ∀ x, p.CoverAt x) where
  centers : p.Centers
  parameters : Parameters F
  geometry : F.Geometry
  projected : ∀ q L, F.ProjectedRoots geometry q L
  matching : ∀ q L, (S.diagram q).table.matchRoot '' (S.forward q L).roots =
    (F.ambient geometry q).kept L
  N : NonstandardCentralizers (F.geometry geometry)
  directions : N.r = S.r
  original : N.diagram = F.ambient geometry
  barRoots : ∀ L, N.barRoots L = B.datum.coroot '' L.roots
  epsRoots : ∀ q l, (N.diagram q).first (N.roots q l) = S.first q '' l.roots
  spaces : LeviCentralizerSpaces F.diagram (F.geometry geometry).a
  roots : ∀ q, spaces.roots q = (S.diagram q).T.e₂ '' Set.range (S.diagram q).F.datum.coroot
  projections : ∀ L, F.diagram.dI L ≠ 0 → ((F.geometry geometry).projection L).Surjections
  lie : ∀ x, (Q x).LieDiagram
  compatible : ∀ x, (Q x).Compatible
  ready : ∀ x, ((Q x).covers (compatible x)).Ready geometry N
  P : F.diagram.Common → FixedCenterDiagram (DualTorus D) (DualTorus B)
  realizes : ∀ x, (F.geometry geometry).Realizes x (P x)
  coefficients : ∀ x, (((Q x).covers (compatible x)).selected geometry N (ready x)).Coefficients (P x)
  W : ∀ x, DiagramLeviTransfer (((Q x).covers (compatible x)).selected geometry N (ready x)).data
  isogeny : ∀ x, IsDiagramIsogeny (Q x).table (W x).ψ
  first : ∀ x, (W x).ρ.first = (Q x).first.onDatum
  second : ∀ x, (W x).ρ.second = (Q x).second.onDatum
  c : ∀ x, (((Q x).covers (compatible x)).selected geometry N (ready x)).CorootData (W x)
  charts : ∀ x, (c x).u = (F.left x).chart.u ∧ (c x).v = (Q x).C.h.toAddEquiv ∧
    (c x).e₁ = ((Q x).covers (compatible x)).maps.e₁ ∧ (c x).e₂ = (Q x).T.e₂
  inputs : ∀ x, DescentCoefficientInputs (c x) (P x) (F.diagram.dI x.val.2)

end EllipticRootFamily.Pinnings

/-- The common parametrization through (20), before the inverse correction. -/
def PinnedEllipticDescentStatement (k Γ : Type) [Field k] [CharZero k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
    (D K B : BasedDatum.{0,0,0}) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (π : UnramifiedQuotient k Γ) (S : EllipticRootBase D K B Γ E) (F : EllipticRootFamily S)
    (p : F.Pinnings π) (Q : ∀ x, p.CoverAt x), EllipticRootFamily.Pinnings.Adapted Q →
    Nonempty (EllipticRootFamily.Pinnings.Descent Q)

end Langlands.Endoscopy.Weighted
