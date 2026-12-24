import Langlands.Stabilization.Local.EndoscopicSpectrum

/-! # Schwartz property and rationality of the map ε_M̃, MW VIII.4.4 (6)–(7) -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.EpsilonSpectrum
open Spectral Schwartz Endoscopy.SimultaneousTransfer CompactSystem EndoscopicSpectrum

universe z m n

/-- The class of a compactly supported test: for every linear form its spectral function is
the restriction to the imaginary torus of a regular function on the complex torus, and the
class has both spectral properties for every family of linear forms. -/
def CompactSpectrumStatement : Prop :=
  ∀ {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V} {κ : Type z}
    (coroot : κ → V) {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {D : HeightChart M Λ}
    {j : Type n} (O : OrbitalChart D j) (c : O.compact.Q),
    (∀ T : O.compact.Q →ₗ[ℂ] ℂ, ∃ g ∈ regular Λ,
      classSpectralFunction O T (O.ofCompact c) = imaginaryRestriction g) ∧
    ∀ π : Set (O.compact.Q →ₗ[ℂ] ℂ), HasSpectrum O coroot π (O.ofCompact c)

/-- A class equal to a class with both spectral properties plus the class of a compactly
supported test, or to the difference of two such classes plus the class of a compactly
supported test, has both spectral properties, for the given linear forms and for their
linear combinations. -/
def CorrectionSpectrumStatement : Prop :=
  ∀ {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}, FullLattice Λ →
  ∀ {κ : Type z} (coroot : κ → V) {M : Type m} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {D : HeightChart M Λ} {j : Type n} (O : OrbitalChart D j)
    (π : Set (O.compact.Q →ₗ[ℂ] ℂ)),
    (∀ (e a : O.almost.Q) (c : O.compact.Q), e = a + O.ofCompact c →
      HasSpectrum O coroot π a →
      HasSpectrum O coroot π e ∧ HasSpectrum O coroot (Submodule.span ℂ π) e) ∧
    ∀ (e a b : O.almost.Q) (c : O.compact.Q), e = a - b + O.ofCompact c →
      HasSpectrum O coroot π a → HasSpectrum O coroot π b →
      HasSpectrum O coroot π e ∧ HasSpectrum O coroot (Submodule.span ℂ π) e

/-- Assertions (6) and (7) of VIII.4.4, from the linearity of the spectral properties and the
finiteness of the height components of compact classes. -/
def EpsilonSpectrumStatement : Prop :=
  LinearStatement.{z,m,n} → ClassCoefficientStatement.{z,m,n} →
    CompactSpectrumStatement.{z,m,n} ∧ CorrectionSpectrumStatement.{z,m,n}

end Langlands.Stabilization.Local.EpsilonSpectrum
