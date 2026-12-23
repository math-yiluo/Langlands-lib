import Langlands.Endoscopy.Weighted.TransportPole
import Langlands.Endoscopy.TwistedSpaceChart

/-! # Conjugation and change of representative for a rank-one radical -/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t u v w z

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- A Borel choice of Levi representatives for a closed subgroup. -/
def QuotientBorelSectionStatement : Prop :=
  ∀ (M : Type w) [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] (A : Subgroup M), IsClosed (A : Set M) →
    ∃ r : LeftQuotient A → M, Measurable r ∧ Function.RightInverse r (leftQuotientMap A)

/-- One coordinate at the base point and an eigenline under the Levi
suffice to realize the transport data on the entire quotient. -/
def ConjugateWallStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} {A : Subgroup M} {H : Subgroup G}
    {F : Type t} [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {I : Type} [Fintype I] {S : Finset (I → ℤ)} {δ : Torus F I → ℝ≥0}
    (N : ParabolicMotion B C A H (𝓝[positions F S] 1) δ) (χ : Torus F I → F),
    (∀ (m : M) (u : N.D.P.U), N.D.P.i m * u.val * (N.D.P.i m)⁻¹ ∈ N.D.P.U) →
    ∀ {n : ℕ} {κ : Type} [Fintype κ] (Δ : F → (Fin n → F) → Fin n → F)
    (f : (Fin n → F) → κ → F) (s : ℝ) (h : G → ℝ)
    (η : Measure F) [SigmaFinite η] [NullSingletonClass η] (π : N.D.P.U → Fin n → F),
    QuasiMeasurePreserving π N.D.P.du (Measure.pi fun _ => η) →
    (∀ᶠ b in 𝓝[positions F S] 1, ∀ u, π (N.D.P.commutator (N.p b) u) = Δ (χ b - 1) (π u)) →
    ∀ (ρ : G →* Module.End F (κ → F)) (v : κ → F) (ξ : M →* Fˣ),
    (∀ w, Continuous fun m => ρ (N.D.P.i m) w) → Continuous ξ →
    (∀ m, ρ (N.D.P.i m) v = (ξ m : F) • v) →
    (∀ u : N.D.P.U, f (π u) = ρ u.val⁻¹ v) →
    (∀ u : N.D.P.U, h u.val = ‖f (π u)‖ ^ s) →
    N.WallCoordinates χ Δ f s h

def WallRepresentativeStatement : Prop :=
  QuotientBorelSectionStatement.{w} ∧ ConjugateWallStatement.{t,u,v,w,z}

end Langlands.Endoscopy.Weighted.Unramified
