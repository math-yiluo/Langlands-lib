import Langlands.Stabilization.Local.EndoscopicPeriods
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Spectra of characters induced from a proper Levi, MW VIII.3.6 -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.EndoscopicSpectrum
open Spectral Schwartz

universe u v w t s

variable {V W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {Γ : AddSubgroup V} {Λ : AddSubgroup W}

/-- A projection of height spaces carrying the lower lattice into the upper one. -/
structure Projection (Γ : AddSubgroup V) (Λ : AddSubgroup W) where
  p : V →ₗ[ℝ] W
  maps : ∀ y : Γ, p y ∈ Λ

namespace Projection
variable (P : Projection Γ Λ)

def onHeights (y : Γ) : Λ := ⟨P.p y, P.maps y⟩

/-- The source rays that can occur in the denominator have nonzero projection
on allowed rays at the target. -/
def Rays {ι κ : Type v} (r : ι → V) (a : κ → W) : Prop :=
  ∀ i, r i ≠ 0 → P.p (r i) ≠ 0 ∧ ∃ j, ∃ b : ℝ, 0 < b ∧ P.p (r i) = b • a j

/-- Sum of the lower coefficients at one projected height. -/
def push (c : Γ → ℂ) (x : Λ) : ℂ := ∑' y : P.onHeights ⁻¹' {x}, c y.val

/-- A compact slice at the projected height `x`, specified on orbital rows. -/
def Slice {R : Type u} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
    [LocallyCompactSpace R] [TotallyDisconnectedSpace R] {H : HeightChart R Γ} {j : Type w}
    (O : OrbitalChart H j) (q : O.almost.Q) (x : Λ) (f : O.compact.Q) : Prop :=
  ∀ i, O.compact.eval i f = if P.onHeights (O.ht i) = x then O.almost.eval i q else 0

/-- A single nonzero term of the descent formula. The second projection
separates points of each fibre and takes only finitely many values on the support. -/
def ProjectionStatement : Prop :=
  FourierSeriesStatement.{v} →
  ∀ {V W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {Γ : AddSubgroup V} {Λ : AddSubgroup W} (P : Projection Γ Λ), FullLattice Γ →
  ∀ {ι κ : Type v} (r : ι → V) (a : κ → W), P.Rays r a →
  ∀ {R : Type u} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
    [LocallyCompactSpace R] [TotallyDisconnectedSpace R] {H : HeightChart R Γ} {j : Type w}
    (O : OrbitalChart H j) (T : O.compact.Q →ₗ[ℂ] ℂ) (q : O.almost.Q)
    (f : Λ → O.compact.Q) {Z : Type s} (b : Γ → Z) (K : Finset Z),
    Function.Injective (fun y => (P.onHeights y,b y)) →
    (∀ i, b (O.ht i) ∉ K → O.almost.eval i q = 0) → (∀ x, P.Slice O q x (f x)) →
    Good r (classCoefficient O T q) →
    (∀ x, T (f x) = P.push (classCoefficient O T q) x) ∧
    Good a (fun x => T (f x)) ∧
    ∀ μ : W →ₗ[ℝ] ℝ, series (fun x => T (f x)) (QuotientAddGroup.mk μ) =
      classSpectralFunction O T q (QuotientAddGroup.mk (μ.comp P.p))

/-- Combine the projected terms with the coefficients of VIII.3.5.
Only the terms with nonzero coefficient require the spectral estimates. -/
def InducedSumStatement : Prop :=
  FourierSeriesStatement.{v} →
  ∀ {V W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {Γ : AddSubgroup V} {Λ : AddSubgroup W} (P : Projection Γ Λ), FullLattice Λ →
  ∀ {κ : Type v} (a : κ → W) {J : Type t} [Fintype J] (d : J → ℂ)
    (c : Λ → ℂ) (f : J → Λ → ℂ) (g : J → Γ → ℂ),
    (∀ x, c x = ∑ L, d L * f L x) →
    (∀ L, d L ≠ 0 → Good a (f L) ∧ ∀ μ : W →ₗ[ℝ] ℝ,
      series (f L) (QuotientAddGroup.mk μ) = series (g L) (QuotientAddGroup.mk (μ.comp P.p))) →
    Good a c ∧ ∀ μ : W →ₗ[ℝ] ℝ, series c (QuotientAddGroup.mk μ) =
      ∑ L, d L * series (g L) (QuotientAddGroup.mk (μ.comp P.p))

def InducedSpectrumStatement : Prop :=
  ProjectionStatement.{u,v,w,s} ∧ InducedSumStatement.{v,t}

end Projection
end Langlands.Stabilization.Local.EndoscopicSpectrum
