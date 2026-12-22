import Langlands.Stabilization.Local.EndoscopicTheta
import Langlands.Stabilization.Local.Schwartz.Rationality

/-! # Spectral properties of the first endoscopic maps, MW VIII.3.1(4) -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.EndoscopicSpectrum
open Spectral Schwartz Endoscopy.SimultaneousTransfer CompactSystem

universe u v w r k l z m n

variable {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V} {κ : Type z}

/-- The two spectral properties for one sequence of height coefficients. -/
def Good (coroot : κ → V) (c : Λ → ℂ) : Prop :=
  RapidlyDecreasing c ∧ ∃ F : Torus Λ → ℂ, IsCorootRational coroot F ∧
    series c = imaginaryRestriction F

/-- The two properties on an almost compact class tested against a family of characters. -/
def HasSpectrum {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {D : HeightChart M Λ} {j : Type n}
    (O : OrbitalChart D j) (coroot : κ → V) (π : Set (O.compact.Q →ₗ[ℂ] ℂ))
    (q : O.almost.Q) : Prop :=
  IsSchwartzClass O π q ∧ ∀ T ∈ π, HasRationalSpectrum O coroot T q

/-- Linearity in both the character and the almost compact class, including linear
combinations of elliptic and induced characters. -/
def LinearStatement : Prop :=
  ∀ {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}, FullLattice Λ →
  ∀ {κ : Type z} (coroot : κ → V),
    (∃ U : Submodule ℂ (Λ → ℂ), ∀ c, c ∈ U ↔ Good coroot c) ∧
    ∀ {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
      [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {D : HeightChart M Λ} {j : Type n}
      (O : OrbitalChart D j) (π : Set (O.compact.Q →ₗ[ℂ] ℂ)),
      (∃ U : Submodule ℂ O.almost.Q, ∀ q, q ∈ U ↔ HasSpectrum O coroot π q) ∧
      ∀ q, HasSpectrum O coroot π q → HasSpectrum O coroot (Submodule.span ℂ π) q

/-- Stable subtraction and both first maps preserve the spectral bounds with
respect to a common collection of coroot rays. -/
def FirstStatement : Prop :=
  ∀ {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}, FullLattice Λ →
  ∀ {κ : Type z} (coroot : κ → V)
    {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {D : HeightChart M Λ} {j : Type n}
    (O : OrbitalChart D j) (π : Set (O.compact.Q →ₗ[ℂ] ℂ))
    {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) (base : Row A O.almost.Q),
    (∀ G x, HasSpectrum O coroot π (base G x)) →
    (∀ G x, HasSpectrum O coroot π (S.subtract base G x)) ∧
    (∀ G x, HasSpectrum O coroot π (S.stable base G x)) ∧
    (∀ G x, HasSpectrum O coroot π (EndoscopicFamily.principal S base G x)) ∧
    ∀ {C : Tests.{u,v}} (F : EndoscopicFamily.{u,v,w,k,l} C B W) x,
      HasSpectrum O coroot π (F.theta S base x)

def EndoscopicSpectrumStatement : Prop :=
  FourierSeriesStatement.{z} → LinearStatement.{z,m,n} ∧ FirstStatement.{u,v,w,r,k,l,z,m,n}

end Langlands.Stabilization.Local.EndoscopicSpectrum
