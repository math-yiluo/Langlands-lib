import Langlands.Stabilization.Local.ChamberDescent
import Langlands.Stabilization.Local.ChamberTranslation

/-! # Compact weighted characters on a family of imaginary twists -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.Chamber
open GMFamily Spectral

universe u v

/-- Data of a single inducing family for VIII.1.3(1), with the common
polar divisor chosen for all input tests. -/
structure InducingFamily (V : Type v) [AddCommGroup V] [Module ℂ V] where
  E : Type u
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  R : Finset E
  neg : ∀ r ∈ R, -r ∈ R
  a : Submodule ℝ E
  Λ : AddSubgroup a
  full : FullLattice Λ
  σ : Measure (RealTorus Λ)
  [haar : σ.IsAddHaarMeasure]
  [prob : IsProbabilityMeasure σ]
  ω : parabolics R a → a → ℝ
  partition : IsPartition ω
  w : parabolics R a → a →ₗ[ℝ] ℝ
  dir : ∀ P, Direction P (w P)
  poles : List (↥Λ × ℂ)
  rays : OnCorootRays (fun r : R => restrictedRoot a r) poles
  ν : parabolics R a → a →ₗ[ℝ] ℝ
  deep : ∀ P, DeepShift (w P) (ν P) poles
  J : V →ₗ[ℂ] (AffineTorus Λ → ℂ)
  rational : ∀ f, ClearsAt (J f) 0 (denominator poles)

attribute [instance] InducingFamily.norm InducingFamily.inner InducingFamily.fd
  InducingFamily.haar InducingFamily.prob

namespace InducingFamily
variable {V : Type v} [AddCommGroup V] [Module ℂ V] (D : InducingFamily.{u,v} V)

abbrev Parameter := RealTorus D.Λ

/-- Formula (1), including imaginary twists of the inducing representation. -/
def compactJ (f : V) (μ : D.Parameter) : ℂ :=
  chamberSum D.σ D.ω D.ν (Spectral.twist μ (D.J f))

/-- Paley–Wiener condition on one imaginary torus. -/
def Polynomial (a : D.Parameter → ℂ) : Prop :=
  ∃ (s : Finset D.Λ) (c : D.Λ → ℂ), ∀ μ, a μ = ∑ x ∈ s, phase x μ * c x

/-- The change of variables for two presentations of an induced representation.
The last condition compares the integrands after removing the affine exponential. -/
def Relabels (D' : InducingFamily.{u,v} V) (μ : D.Parameter) (μ' : D'.Parameter) : Prop :=
  ∃ (e : D.Λ ≃ D'.Λ) (q : parabolics D.R D.a ≃ parabolics D'.R D'.a)
    (j : D.Parameter ≃ᵐ D'.Parameter), MeasurePreserving j D.σ D'.σ ∧
    (∀ P (x : D.Λ), D.ω P x = D'.ω (q P) (e x)) ∧
    ∀ f x P t, coefficient (Spectral.twist μ (D.J f)) x (contour (D.ν P) t) =
      coefficient (Spectral.twist μ' (D'.J f)) (e x) (contour (D'.ν (q P)) (j t))

/-- Analytic properties of the compact weighted character before applying
the Paley–Wiener theorem. -/
def CompactCharacterStatement : Prop :=
  ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (D : InducingFamily.{u,v} V),
    (∃ T : V →ₗ[ℂ] (D.Parameter → ℂ), ∀ f, T f = D.compactJ f) ∧
    (∀ f, D.Polynomial (D.compactJ f)) ∧
    (∀ f μ ν, (∀ P, DeepShift (D.w P) (ν P) D.poles) →
      {x : D.Λ | ∃ P, summand D.σ D.ω ν (Spectral.twist μ (D.J f)) x P ≠ 0}.Finite ∧
      D.compactJ f μ = chamberSum D.σ D.ω ν (Spectral.twist μ (D.J f))) ∧
    (∀ f, (∀ z, denominator D.poles z ≠ 0 → D.J f (z, 1) = 0) → D.compactJ f = 0) ∧
    ∀ (D' : InducingFamily.{u,v} V) μ μ', D.Relabels D' μ μ' →
      ∀ f, D.compactJ f μ = D'.compactJ f μ'

end InducingFamily
end Langlands.Stabilization.Local.Chamber
