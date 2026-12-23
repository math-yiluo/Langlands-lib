import Langlands.Stabilization.Local.WeightedDifference
import Langlands.Stabilization.Local.EndoscopicVanishing
import Langlands.Stabilization.Local.Schwartz.CuspidalVanishing
import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # Conditional comparison of the compact maps and weighted integrals, MW VIII.4.3 -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.LinkPair
open Spectral Chamber Schwartz GMFamily EndoscopicSpectrum

universe u v w r s t e z j k

/-- The trace of a compact difference agrees with the difference of the
rational continuations away from a finite union of coroot hyperplanes. -/
def TraceDifference {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}
    (σ : Measure (RealTorus Λ)) (ω : parabolics R a → a → ℝ) (h : Torus Λ → ℂ) : Prop :=
  ∃ (F G : Torus Λ → ℂ) (K : List (↥Λ × ℂ)), Vanishes σ ω F ∧ Vanishes σ ω G ∧
    OnCorootRays (fun r : R => restrictedRoot a r) K ∧
    ∀ z, denominator K z ≠ 0 → h z = F z - G z

/-- One system of deep shifts suffices for the two chamber sums and the
comparison of their traces. -/
def CommonShiftStatement : Prop :=
  ∀ {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} (a : Submodule ℝ E), (∀ r ∈ R, -r ∈ R) →
  ∀ {Λ : AddSubgroup a}, FullLattice Λ →
  ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (ω : parabolics R a → a → ℝ) (h : Torus Λ → ℂ), TraceDifference σ ω h →
    ∃ ν : parabolics R a → (a →ₗ[ℝ] ℝ), chamberCoefficient σ ω ν h = 0

variable {L : Type r} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {M : L → LeviChart.{u,v,w}} {Γ : Type s} (D : LinkPair M Γ)

/-- The proper constant terms tested by orbital functionals. Each has the
two descent expansions of VIII.1.6 and VIII.3.5, with agreement on the
contributing lower pairs by induction. -/
structure Descent (J : Type j) (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  ct : J → Module.Dual ℂ (M ⊥).orb.almost.Q
  aG : Submodule ℝ E
  aM : Submodule ℝ E
  aR : J → Submodule ℝ E
  K : J → Type k
  [finite : ∀ i, Fintype (K i)]
  aL : ∀ i, K i → Submodule ℝ E
  ordinary : ∀ i, K i → Module.Dual ℂ (M ⊤).orb.compact.Q
  endoscopic : ∀ i, K i → Module.Dual ℂ (M ⊤).orb.compact.Q
  first : ∀ i f, ct i (D.θ ⊥ f) = ∑ l, (Weighted.descentD aG (aR i) aM (aL i l) : ℂ) * ordinary i l f
  second : ∀ i f, ct i (D.θE ⊥ f) = ∑ l, (Weighted.descentD aG (aR i) aM (aL i l) : ℂ) * endoscopic i l f
  lower : ∀ i l, Weighted.descentD aG (aR i) aM (aL i l) ≠ 0 → ordinary i l = endoscopic i l

attribute [instance] Descent.finite

/-- Trace and separation hypotheses for compact lifts of the difference. -/
def Elliptic {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}
    (σ : Measure (RealTorus Λ)) (ω : parabolics R a → a → ℝ)
    {J : Type j} (C : D.Descent.{u,v,w,r,s,e,j,k} J E) {Rep : Type z}
    (tr : Rep → (M ⊥).orb.compact.Q →ₗ[ℂ] (Torus Λ → ℂ)) : Prop :=
  (∀ ρ x, tr ρ x ∈ regular Λ) ∧
  (∀ ρ f x, (M ⊥).orb.ofCompact x = D.difference f → TraceDifference σ ω (tr ρ x)) ∧
  ∀ x, (∀ i, C.ct i ((M ⊥).orb.ofCompact x) = 0) →
    (∀ ρ, tr ρ x (point Λ 0) = 0) → x = 0

/-- VIII.3.8 and VIII.3.9, conditional on VIII.4.3(1). -/
def ComparisonStatement : Prop :=
  OrbitalChart.CompactClassStatement.{u,v,w} → CuspidalSeparationStatement.{e,u,z} →
  ∀ {L : Type r} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {M : L → LeviChart.{u,v,w}} {Γ : Type s} (D : LinkPair M Γ)
    (H : Type t) [Group H] [MulAction H (M ⊥).G] (supp : Γ → Set (M ⊥).G), D.Support H supp →
  ∀ {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a},
    (∀ r ∈ R, -r ∈ R) → FullLattice Λ →
  ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (ω : parabolics R a → a → ℝ), IsPartition ω →
  ∀ {J : Type j} (C : D.Descent.{u,v,w,r,s,e,j,k} J E) {Rep : Type z}
    (tr : Rep → (M ⊥).orb.compact.Q →ₗ[ℂ] (Torus Λ → ℂ)), D.Elliptic σ ω C tr →
    D.Stabilized → D.θE ⊥ = D.θ ⊥ ∧ D.cIE = D.cI

def ConditionalComparisonStatement : Prop :=
  CommonShiftStatement.{e} ∧ ComparisonStatement.{u,v,w,r,s,t,e,z,j,k}

end Langlands.Stabilization.Local.LinkPair
