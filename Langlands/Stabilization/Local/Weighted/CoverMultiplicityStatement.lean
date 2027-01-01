import Langlands.Stabilization.Local.Weighted.CoverClassesStatement
import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows

/-! # Rational orbits over one rational class in stable covering comparisons -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S : SourceSpace F} (C : CentralCoverChart G S)

/-- Rational conjugacy to the indicated central translate of a projection. -/
def liesOver (z : C.Z) (p : Regular G.α) (a : Regular S.α) : Prop :=
  ∃ u, (rationalTwist G.α).conj u p.val = z.val * C.proj a.val

/-- The part of a finite set of star representatives lying above `p`. -/
def above (z : C.Z) (p : Regular G.α) (A : Finset (Regular S.α)) : Finset (Regular S.α) :=
  A.filter (C.liesOver z p)

end CentralCoverChart
open CentralCoverChart

/-- The double class multiplicity and the corresponding finite sum formula
in the proof of MW III.3.5. -/
def CoverMultiplicityLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G S : SourceSpace F} (C : CentralCoverChart G S),
    C.fullImage.Normal → G.D.ω = 1 →
    (G.D.Coherent → ∀ (p q : Regular G.α) (u : rationalPoints G.G),
      (rationalTwist G.α).conj u p.val = q.val →
      C.doubleCount (torus G p) = C.doubleCount (torus G q)) ∧
    ((∀ y ∈ C.upstairs, ∀ x, x⁻¹ * y * x ∈ C.upstairs) →
    ∀ U, C.Representatives U → ∀ (z : C.Z) (p : Regular G.α), C.Z ≤ torus G p →
    torus G p = (rationalTwist G.α).centralizer p.val →
    ∀ b : rationalPoints G.G → Regular S.α,
    (∀ u, (b u).val ∈ C.upstairs ∧ (rationalTwist G.α).conj u p.val = z.val * C.proj (b u).val) →
    (∀ u v, (∃ x, (rationalTwist S.α).conj x (b u).val = (b v).val) ↔
      leftQuotientMap (torus G p ⊔ C.fullImage) u = leftQuotientMap (torus G p ⊔ C.fullImage) v) ∧
    ∀ A : Finset (Regular S.α), (∀ a ∈ A, a.val ∈ C.upstairs) →
      (∀ a ∈ A, ∀ d ∈ A, ∀ x, (rationalTwist S.α).conj x a.val = d.val → a = d) →
      (∀ u, ∃ a ∈ A, ∃ x, (rationalTwist S.α).conj x a.val = (b u).val) →
      (C.above z p A).card = C.doubleCount (torus G p) ∧
      ∀ H : Regular S.α → ℂ,
        (∀ a d : Regular S.α, ∀ x, (rationalTwist S.α).conj x a.val = d.val → H a = H d) →
        ∑ a ∈ C.above z p A, H a = (C.doubleCount (torus G p) : ℂ) * (U.card : ℂ)⁻¹ *
          ∑ u ∈ U, H (b u))

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.liesOver
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.above
#check Langlands.Stabilization.Local.Weighted.CoverMultiplicityLaws
end Langlands.Stabilization.Local.Weighted
