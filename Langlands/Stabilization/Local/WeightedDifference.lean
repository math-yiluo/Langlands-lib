import Langlands.Stabilization.Local.CompactThetaExtension
import Langlands.Stabilization.Local.CompactWeighted
import Langlands.Stabilization.Local.CompactClass

/-! # The two link formulas and the difference at infinity, MW VIII.4.3–4 -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local

universe u v w r s t

/-- The ordinary and endoscopic link formulas with common upper and lower
endpoints. The induction hypotheses concern different open ends of the interval. -/
structure LinkPair {L : Type r} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    (M : L → LeviChart.{u,v,w}) (Γ : Type s) where
  I : ∀ l, Γ → Module.Dual ℂ (M l).orb.almost.Q
  IE : ∀ l, Γ → Module.Dual ℂ (M l).orb.almost.Q
  cI : Γ → Module.Dual ℂ (M ⊤).orb.compact.Q
  cIE : Γ → Module.Dual ℂ (M ⊤).orb.compact.Q
  θ : ∀ l, (M ⊤).orb.compact.Q →ₗ[ℂ] (M l).orb.almost.Q
  θE : ∀ l, (M ⊤).orb.compact.Q →ₗ[ℂ] (M l).orb.almost.Q
  diag : θ ⊤ = (M ⊤).orb.ofCompact
  diagE : θE ⊤ = (M ⊤).orb.ofCompact
  link : ∀ γ f, cI γ f = ∑ l, I l γ (θ l f)
  linkE : ∀ γ f, cIE γ f = ∑ l, IE l γ (θE l f)
  proper : ∀ l, l ≠ ⊤ → ∀ γ, IE l γ = I l γ
  above : ∀ l, l ≠ ⊥ → θE l = θ l

namespace LinkPair
variable {L : Type r} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {M : L → LeviChart.{u,v,w}} {Γ : Type s} (D : LinkPair M Γ)

/-- Ordinary minus endoscopic compact theta at the bottom. -/
def difference := D.θ ⊥ - D.θE ⊥

/-- The defect of geometric stabilization at the top on compact tests. -/
def defect (γ : Γ) := (D.IE ⊤ γ - D.I ⊤ γ).comp (M ⊤).orb.ofCompact

/-- VIII.4.3(1) for the specified family of geometric distributions. -/
def Stabilized : Prop := ∀ γ f,
  D.IE ⊤ γ ((M ⊤).orb.ofCompact f) = D.I ⊤ γ ((M ⊤).orb.ofCompact f)

/-- The geometric hypotheses for the compactness step. At a fixed height,
orbital values can be tested by distributions supported at that height. -/
structure Support (H : Type t) [Group H] [MulAction H (M ⊥).G]
    (supp : Γ → Set (M ⊥).G) : Prop where
  ordinary : SupportedOnCompact H supp (fun γ f => D.cI γ f)
  endoscopic : SupportedOnCompact H supp (fun γ f => D.cIE γ f)
  invariant : ∀ (h : H) x, (M ⊥).height.height (h • x) = (M ⊥).height.height x
  detects : ∀ y (x : (M ⊥).orb.almost.Q),
    (∀ γ, (∀ a ∈ supp γ, (M ⊥).height.height a = y) → D.I ⊥ γ x = 0) →
    ∀ i, (M ⊥).orb.ht i = y → (M ⊥).orb.almost.eval i x = 0

def DefectFormula : Prop :=
  ∀ γ f, D.defect γ f = D.cIE γ f - D.cI γ f + D.I ⊥ γ (D.difference f)

def CompactIdentity : Prop :=
  ∀ γ f, D.cI γ f - D.cIE γ f = D.I ⊥ γ (D.difference f)

def AtInfinity (H : Type t) [Group H] [MulAction H (M ⊥).G] (supp : Γ → Set (M ⊥).G) : Prop :=
  ∀ f, ∃ Ω : Set (M ⊥).G, IsCompact Ω ∧ ∀ γ, Disjoint (supp γ) (saturation H Ω) →
    D.defect γ f = D.I ⊥ γ (D.difference f)

def CompactDifference : Prop :=
  ∀ f, D.difference f ∈ LinearMap.range (M ⊥).orb.ofCompact

/-- VIII.4.3(2) and the calculation for VIII.4.4(4), keeping the sign of
the bottom term determined by subtraction of the link formulas. -/
def WeightedDifferenceStatement : Prop :=
  OrbitalChart.CompactClassStatement.{u,v,w} →
  ∀ {L : Type r} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {M : L → LeviChart.{u,v,w}} {Γ : Type s} (D : LinkPair M Γ),
    D.DefectFormula ∧ (D.Stabilized → D.CompactIdentity) ∧
    ∀ (H : Type t) [Group H] [MulAction H (M ⊥).G] (supp : Γ → Set (M ⊥).G),
      D.Support H supp → D.AtInfinity H supp ∧ (D.Stabilized → D.CompactDifference)

end LinkPair
end Langlands.Stabilization.Local
