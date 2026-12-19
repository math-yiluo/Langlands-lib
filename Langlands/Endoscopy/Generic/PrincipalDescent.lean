import Langlands.Endoscopy.Generic.PrincipalRealization
import Langlands.Endoscopy.Tempered.CycleDescentStatement

/-! # Projected principal tests and descent through an intermediate Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory Filter ECR Tempered

universe u v w i g r o a l h x y z k j m p q s

namespace PrincipalTests
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    {L : Principal.{u,v,w,i,g,r,l,a} S P} {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    (R : PrincipalTests L G H) (π : Module.End ℂ (SchwartzBruhat H))

/-- Restrict the matching relation to the connected images of fixed tests. -/
def projectedPrincipal : Principal S P :=
  { L with matching := fun e f h => L.matching e f h ∧ ∃ y, π y = y ∧ R.connected y = h }

/-- The change is entirely in the matching relation. -/
def projected : PrincipalTests (R.projectedPrincipal π) G H := ⟨R.twist, R.connected⟩

end PrincipalTests

/-- Apply the projection after passage to group tests. -/
def RegularChart.projected {H Y J : Type*} [TopologicalSpace H] [TopologicalSpace Y]
    (B : RegularChart H Y J) (π : Module.End ℂ (SchwartzBruhat H)) : RegularChart H Y J :=
  ⟨fun n y => π (B.chart n y), B.regular⟩

/-- Compose standard and nonstandard Lie transfer, then descend to projected
group tests using orbital identities. The projection may be the identity. -/
def PrincipalDescentStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (Q : PacketTable.{u,v,w,i,g,r,o} K) (D : Q.Transfers.{u,v,w,i,g,r,o,a}) (t : Key K)
    {G : Type l} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {H : Type h} [Group H] [TopologicalSpace H]
    (α : G ≃ₜ* (D.gl t).glGroup.X) (β : H ≃ₜ* (Q.group t).identity.toSubgroup)
    (π : Module.End ℂ (SchwartzBruhat H)),
    let R := tablePrincipalTests Q D t α β
    ∀ {X : Type x} [TopologicalSpace X] {Y : Type y} [TopologicalSpace Y]
      {Z : Type z} [TopologicalSpace Z] {O : Type k} [Fintype O]
      {J : Type j} [Fintype J] {M : Type m} [Fintype M]
      (A : RegularChart G X O) (B : RegularChart H Y J)
      (F : Module.End ℂ (SchwartzBruhat X)) (F' : Module.End ℂ (SchwartzBruhat Z))
      (N : O → Distribution X) (N' : M → Distribution Z)
      (std : SchwartzBruhat X → SchwartzBruhat Z → Prop)
      (nst : SchwartzBruhat Z → SchwartzBruhat Y → Prop)
      (d : ℝ) (c γ : ℂ) (Δ : O → ℂ),
      D.ECR1 t → (∀ f, π (π f) = π f) →
      0 < d → ‖c‖ = 1 → ‖γ‖ = 1 → (∀ r, ‖Δ r‖ = 1) →
      (∀ r, A.regular r = (N r).comp F) →
      (∀ x, ∃ z, std x z) → (∀ z, ∃ y, nst z y) →
      (∀ x z, std x z → std (γ • F x) (F' z)) →
      (∀ x z, std x z → ∑ b, N' b z = ∑ r, Δ r * N r x) →
      (∀ z y, nst z y → ∑ j, B.regular j y = ∑ b, N' b (F' z)) →
    ∀ {I : Type p} (θ : G →* G) (T : TwistedTransferDatum.{l,p,q} G θ I)
      (SO : I → Distribution H) (U : ℕ → I → Distribution Z),
      (∀ (f : SchwartzBruhat G) h, T.Matches SO f h → R.Matches f h) →
      (∀ x z, std x z → ∀ᶠ n in atTop, T.Matches (U n) (A.chart n x) z) →
      (∀ z y, nst z y → ∀ᶠ n in atTop, ∀ i,
        SO i (π (B.chart n ((c * d) • y))) = U n i z) →
    ∀ {E : Type s} [Group E] [MulAction E J] [MulAction.IsPretransitive E J]
      (adH : E → H ≃ₜ* H) (adY : E → Y ≃ₜ Y),
      (∀ e j y, B.regular j (Hecke.TestFunction.pullback (adY e) y) = B.regular (e • j) y) →
      (∀ e y, ∀ᶠ n in atTop, B.chart n (Hecke.TestFunction.pullback (adY e) y) =
        Hecke.TestFunction.pullback (adH e).toHomeomorph (B.chart n y)) →
      (∀ e i h, SO i (π (Hecke.TestFunction.pullback (adH e).toHomeomorph h)) = SO i (π h)) →
      ECR1Statement (Q.packet t) (R.projectedPrincipal π) ∧
      (∀ f h, (R.projected π).Matches f h ↔ R.Matches f h ∧ π h = h) ∧
      (B.projected π).AdjointTests (R.projected π).Matches ∧
      A.Transfers (B.projected π) (R.projected π).Matches d (c * γ) Δ

end Langlands.Endoscopy.Generic
