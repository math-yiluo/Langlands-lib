import Langlands.Stabilization.Local.Archimedean.CompactRationalCharacter
import Langlands.Endoscopy.Archimedean.CompactTransfer
import Langlands.Endoscopy.SimultaneousTransfer

/-! # The compact constant term of MW IX.5.8 -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer MeasureTheory
open scoped ContDiff

namespace Langlands.Stabilization.Local.Archimedean

open WeightedReal
universe u v w r s t y

/-- Elliptic inducing families indexed before Weyl identifications. Their traces are
linear forms on the compact orbital quotient in fixed Haar coordinates. -/
structure RealCompactSpectrum (G M : Tests.{v,w}) (I : Type r) (L : Type s) where
  family : I → RealInducer.{u,v} G.Test
  label : I → L
  trace : ∀ i, (family i).a → M.Q →ₗ[ℂ] ℂ
  weyl : ∀ i j, (family i).a → (family j).a → ℂ → Prop
  trace_weyl : ∀ i j x z c, weyl i j x z c → trace i x = c • trace j z

namespace RealCompactSpectrum

variable {G M : Tests.{v,w}} {I : Type r} {L : Type s} (S : RealCompactSpectrum.{u,v,w,r,s} G M I L)

/-- All unitary twists, grouped into spectral types. -/
def spectrum : Langlands.Endoscopy.Archimedean.CompactTransfer.Spectrum M.Q where
  Point := Σ i, ↥(S.family i).a
  Label := L
  label p := S.label p.1
  transform := LinearMap.pi fun p => S.trace p.1 p.2

/-- The Paley–Wiener input on compact finite-type classes. The profiles are arbitrary
smooth functions of compact support subject to spectral support and Weyl symmetry
of their positive Fourier transforms. -/
def PaleyWiener : Prop :=
  Function.Injective S.spectrum.transform ∧
  ∀ (F : Finset L) (a : ∀ i, (S.family i).a → ℂ),
    (∀ i, S.label i ∉ F → a i = 0) →
    (∀ i, ∃ b : (S.family i).a → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ a i = heightHat b) →
    (∀ i j x z c, S.weyl i j x z c → a i x = c * a j z) →
    ∃ q : M.Q, ∀ i x, S.trace i x q = a i x

/-- The nonvanishing integrated operators use finitely many spectral types at each
fixed set of compact types. -/
def FiniteOnTypes {κ : Type t} (types : Finset κ → Submodule ℂ G.Test) : Prop :=
  ∀ Ω, ∃ F : Finset L, ∀ f ∈ types Ω, ∀ i, S.label i ∉ F →
    ∀ P, ∀ᵐ t, (S.family i).T ((S.family i).contour f P) t f = 0

/-- Compatibility of the rational characters and weights under the specified Weyl action. -/
def Matches : Prop := ∀ i j x z c, S.weyl i j x z c →
  (S.family i).Relabels (S.family j) x z c

/-- Characterizing pairing of IX.5.8 (ii), including every unitary twist. -/
def Represents (T : G.Test →ₗ[ℂ] M.Q) : Prop :=
  ∀ f i x, S.trace i x (T f) = (S.family i).compactJ f x

/-- Compact constant term on compact bi-finite tests in the chosen measure frames. -/
def compactPhi (h : ∃! T, S.Represents T) : G.Test →ₗ[ℂ] M.Q := h.exists.choose

end RealCompactSpectrum

/-- The real compact constant term, descent to induced characters, and uniform control
of output compact types for any finite set of input compact types. -/
def RealCompactPhiStatement : Prop :=
  ∀ {G M : Tests.{v,w}} {I : Type r} {L : Type s} (S : RealCompactSpectrum.{u,v,w,r,s} G M I L)
    {κ : Type t} (types : Finset κ → Submodule ℂ G.Test),
    (∀ i, (S.family i).Regular) → S.Matches → S.PaleyWiener →
    (∀ f : G.Test, ∃ Ω, f ∈ types Ω) → S.FiniteOnTypes types →
    (∃! T, S.Represents T) ∧
    (∀ h, S.Represents (S.compactPhi h)) ∧
    (∀ i j x z (c : ℂ), S.trace i x = c • S.trace j z →
      ∀ f, (S.family i).compactJ f x = c * (S.family j).compactJ f z) ∧
    ∀ {τ : Type y} (out : Finset τ → Submodule ℂ M.Q),
      S.spectrum.TypeComparison (fun Ω q => q ∈ out Ω) →
      ∀ Ω, ∃ ΩM, ∀ T, S.Represents T → types Ω ≤ (out ΩM).comap T

end Langlands.Stabilization.Local.Archimedean
