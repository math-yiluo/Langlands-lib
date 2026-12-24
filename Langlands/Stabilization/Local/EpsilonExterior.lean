import Langlands.Stabilization.Local.EpsilonMap
import Langlands.Stabilization.Local.WeightedDifference

/-! # Exterior comparison from the two link identities, MW VIII.4.4 -/

noncomputable section

namespace Langlands.Stabilization.Local.Epsilon
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Weighted

universe u v w z t r l s h

/-- The link formulas on regular distributions, in the same orbital
coordinates as the weighted germs. The action preserves the semisimple
parameter of every point of the support. -/
structure RegularLinks {L : Type l} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {M : L → LeviChart.{u,v,w}} {Γ : Type s} (D : LinkPair M Γ)
    {Y : Type z} [TopologicalSpace Y] {p : (M ⊥).Index → Y} (P : Parameters (M ⊥) p)
    (V : Set (M ⊥).Index) (I IE : Dist (M ⊥).orb.compact →ₗ[ℂ] Dist (M ⊤).orb.compact)
    (H : Type h) [Group H] [MulAction H (M ⊥).G] where
  reg : V → Γ
  bottom : ∀ i, D.I ⊥ (reg i) = (M ⊥).orb.almost.eval i.val
  top : ∀ i, (D.I ⊤ (reg i)).comp (M ⊤).orb.ofCompact = I ((M ⊥).orb.compact.eval i.val)
  topE : ∀ i, (D.IE ⊤ (reg i)).comp (M ⊤).orb.ofCompact = IE ((M ⊥).orb.compact.eval i.val)
  supp : Γ → Set (M ⊥).G
  fibre : ∀ i, ∀ x ∈ supp (reg i), P.invariant x = p i.val
  invariant : ∀ (a : H) x, P.invariant (a • x) = P.invariant x
  ordinary : SupportedOnCompact H supp (fun γ f => D.cI γ f)
  endoscopic : SupportedOnCompact H supp (fun γ f => D.cIE γ f)

/-- For a proper Levi the two link expansions and compact support give the
exterior comparison and hence the geometric construction. -/
def ExteriorStatement : Prop :=
  LinkPair.WeightedDifferenceStatement.{u,v,w,l,s,h} → OrbitalChart.CompactClassStatement.{u,v,w} →
  EpsilonGermStatement.{u,w,z,t,r} → EpsilonPatchStatement.{u,v,w,z} →
  EpsilonEvaluationStatement.{u,v,w,z} → EpsilonMapStatement.{u,v,w,z,t,r} →
  QuotientStatement.{u,w} → OrdinaryShalikaLaws.{u,w,z} → OrdinaryShalikaLaws.{u,w,t} →
  ∀ {L : Type l} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {M : L → LeviChart.{u,v,w}} {Γ : Type s} (D : LinkPair M Γ)
    {Y : Type z} [TopologicalSpace Y] [ZeroDimensionalSpace Y] (p : (M ⊥).Index → Y)
    {Z : Type t} [TopologicalSpace Z] (q : (M ⊤).Index → Z) (X : Set Z) (V : Set (M ⊥).Index)
    (I IE : Dist (M ⊥).orb.compact →ₗ[ℂ] Dist (M ⊤).orb.compact)
    (C : GeometricData.{u,v,w,z,t,r} (M ⊥) (M ⊤).orb.compact p q X V I IE)
    (H : Type h) [Group H] [MulAction H (M ⊥).G], RegularLinks D C.param V I IE H →
    Away (M ⊥) (M ⊤).orb.compact p q X V I IE D.difference ∧
    Realizes (M ⊥) (M ⊤).orb.compact p q X V I IE C.param D.difference
      (epsilon (M ⊥) (M ⊤).orb.compact q X V I IE)

/-- Equal weighted forms give the zero map, including the diagonal Levi
case with identical orbital evaluations. -/
def DiagonalStatement : Prop :=
  ∀ (M : LeviChart.{u,v,w}) (B : Tests.{u,w}) {Z : Type t} [TopologicalSpace Z]
    (q : B.Index → Z) (X : Set Z) (V : Set M.Index) (I : Dist M.orb.compact →ₗ[ℂ] Dist B),
    epsilon M B q X V I I = 0

def EpsilonExteriorStatement : Prop :=
  DiagonalStatement.{u,v,w,t} ∧ ExteriorStatement.{u,v,w,z,t,r,l,s,h}

end Langlands.Stabilization.Local.Epsilon
