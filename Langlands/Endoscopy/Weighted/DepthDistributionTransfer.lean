import Langlands.Endoscopy.Weighted.RankUniformTransfer
import Langlands.Endoscopy.Weighted.RegularDistributionTransfer

/-! # Simultaneous transfer on regular Lie parameters of prescribed depth -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Ngo.Nonstandard SimultaneousTransfer OrbitalGerm

universe a x y b z t g u v w o d i f l s

/-- A regular stable parameter belongs to this set if its toral vector
has valuation at least `r` on every integral character. -/
def RegularParameter.depthSet {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type g} [Group Γ] [Finite Γ] {A : BasedDatum}
    (π : UnramifiedQuotient F Γ) (σ : Γ →* A.datum.Aut) (S : Set A.I) (r : ℚ) :
    Set (RegularParameter π σ S) :=
  {p | ∃ X, toralOrbit S X = p.val ∧ ∀ χ, ((r : ℝ) : WithTop ℝ) ≤
    LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (X χ)}

open RegularParameter in
/-- A single pair of graph maps and one transpose serve all depth bounds.
At any given depth the source equation need only hold on that depth set. -/
def DepthDistributionTransferStatement {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    (N : ℕ) {k : Type s} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [CharZero L] {π : UnramifiedQuotient F Γ} (R : ComparisonFields k π L)
    {Ω : Type o} [Fintype Ω] (m : SimpleCorootMatching M Ω)
    (D : Tests.{d,i}) (E : Tests.{f,l}) (ι : RegularParameter R.other ρ.first M.first → D.Index)
    (κ : RegularParameter R.other ρ.second M.second → E.Index) : Prop :=
  Module.finrank ℤ A.X ≤ N → Module.finrank ℤ B.X ≤ N →
  max 2 (eventualBound N) < ringChar k → ψ.LatticeCompatible (ringChar k) →
  Nonempty (matchedCenter m).Clearing ∧
  (∀ C : (matchedCenter m).Clearing, C.coefficient = ρ.coefficient M) ∧
  ∃ (h : ParameterUnits ψ (SeparableClosure F)) (h' : ParameterUnits ψ (SeparableClosure L))
    (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second)
    (j' : RegularParameter R.other ρ.first M.first ≃ RegularParameter R.other ρ.second M.second),
    MapsRegularParameters M π h.1 j ∧ MapsRegularParameters M R.other h'.1 j' ∧
    PairedMatching M R.first R.second j j' ∧
    (∀ r, j '' depthSet π ρ.first M.first r = depthSet π ρ.second M.second r ∧
      j' '' depthSet R.other ρ.first M.first r = depthSet R.other ρ.second M.second r ∧
      ∀ p q, Matches R.first R.second p q →
        (p ∈ depthSet π ρ.first M.first r ↔ q ∈ depthSet R.other ρ.first M.first r)) ∧
    ((∀ f : D.Test, (∀ q, D.orbital (ι q) f = 0) → f ∈ D.kernel) →
     (∀ g : E.Test, (∀ s, E.orbital (κ s) g = 0) → g ∈ E.kernel) →
     (∀ f : D.Test, ∃ g : E.Test, ∀ q, D.orbital (ι q) f = E.orbital (κ (j' q)) g) →
     (∀ g : E.Test, ∃ f : D.Test, ∀ q, D.orbital (ι q) f = E.orbital (κ (j' q)) g) →
     ∃ T : E.Q ≃ₗ[ℂ] D.Q,
       (∀ q, T.toLinearMap.dualMap (D.eval (ι q)) = E.eval (κ (j' q))) ∧
       ∀ r, (regularSpan D (ι '' depthSet R.other ρ.first M.first r)).map T.toLinearMap.dualMap =
           regularSpan E (κ '' depthSet R.other ρ.second M.second r) ∧
         ∀ {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
           {e : V ≃ₗ[ℝ] RealCocharacters A}
           (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
           (X : StableLieFamily M.levi₁ R.other e) (Y : StableLieFamily M.levi₂ R.other (e.trans (realPush ψ))),
           U.A = X.A → W.A = Y.A → U.Unramified → W.Unramified → X.Unramified → Y.Unramified →
           WeightedFacetIndependenceStatement.{a,x,y,g,s,u,v,w} →
           WeightedFacetIndependenceStatement.{b,z,t,g,s,u,v,w} →
           (∀ p ∈ depthSet π ρ.first M.first r, p.Integral → PairedAt M U W p (j p)) →
           (∀ q ∈ depthSet R.other ρ.first M.first r, q.Integral → PairedAt M X Y q (j' q)) →
           (∀ p ∈ depthSet π ρ.first M.first r, U.stable p = (ρ.coefficient M : ℂ) * W.stable (j p)) →
           (∀ q ∈ depthSet R.other ρ.first M.first r, X.stable q = (ρ.coefficient M : ℂ) * Y.stable (j' q)) ∧
           ∀ (C : (matchedCenter m).Clearing) (S : Unramified.Form D) (S' : Unramified.Form E),
             (∀ q ∈ depthSet R.other ρ.first M.first r, S (D.eval (ι q)) = X.stable q) →
             (∀ s ∈ depthSet R.other ρ.second M.second r, S' (E.eval (κ s)) = Y.stable s) →
             ∀ δ ∈ regularSpan D (ι '' depthSet R.other ρ.first M.first r),
               S δ = (C.coefficient : ℂ) * S' (T.toLinearMap.dualMap δ))

end Langlands.Endoscopy.Weighted
