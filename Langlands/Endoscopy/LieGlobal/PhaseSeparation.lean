import Langlands.Endoscopy.LieGlobal.AdelicPhase
import Langlands.HarmonicAnalysis.Bicharacter.Fourier

/-! # The archimedean and finite parts of a quadratic Fourier pairing -/

noncomputable section
open NumberField MeasureTheory
open scoped Matrix FourierTransform Classical

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic
open Automorphic.CuspidalWhittaker HarmonicAnalysis

universe u v

variable {k : Type u} [Field k] {n : ℕ}

/-- Extend the Gram matrix along `ι`. The first row is the frequency. -/
def gramValue {R : Type v} [CommRing R] (B : RationalGL k n) (ι : k →+* R)
    (x y : Fin n → R) : R :=
  ∑ j, y j * ∑ i, x i * ι (B.val i j)

/-- The Fourier transform paired with the half phase. -/
def phaseResponse {X : Type v} [MeasurableSpace X] (μ : Measure X)
    (χ : k → X → X → ℂ) (f : X → ℂ) : ℂ :=
  ∫ x, bicharacterFourier μ (χ 1) f x * χ (2 : k)⁻¹ x x ∂μ

/-- The original test paired with the inverse half phase. -/
def inversePhaseIntegral {X : Type v} [MeasurableSpace X] (μ : Measure X)
    (χ : k → X → X → ℂ) (f : X → ℂ) : ℂ :=
  ∫ x, f x * (χ (2 : k)⁻¹ x x)⁻¹ ∂μ

variable [NumberField k]

local instance : MeasurableSpace (FiniteAdeles k) := borel _
local instance : BorelSpace (FiniteAdeles k) := ⟨rfl⟩
local instance : SecondCountableTopology (FiniteAdeles k) := finiteAdeles_secondCountableTopology k
local instance : LocallyCompactSpace (FiniteAdeles k) := finiteAdeles_locallyCompactSpace k

/-- The archimedean trace character of `t` times the form for the rational
character parameter `b`. -/
def archGramCharacter (B : RationalGL k n) (b t : k) (x y : ArchRow k n) : ℂ :=
  𝐞 (mixedTrace k (mixedEmbedding k b *
    (mixedEmbedding k t * gramValue B (mixedEmbedding k) x y)))

/-- The finite-adelic character of `t` times the form. -/
def finiteGramCharacter (B : RationalGL k n) (ψ : AddChar (Adeles k) ℂ) (t : k)
    (x y : FinRow k n) : ℂ :=
  finiteCharacter k ψ (algebraMap k (FiniteAdeles k) t *
    gramValue B (algebraMap k (FiniteAdeles k)) x y)

/-- The split phase equation, with the ratio between the covolume-one
measure and the product measure retained on the Fourier side. -/
def PhaseSeparationStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k] [CompactSpace (AdeleQuotient k)]
    {n : ℕ} (B : RationalGL k n), B.valᵀ = B.val →
    ∀ (ψ : AddChar (Adeles k) ℂ), IsStandardAdditiveCharacter k ψ →
    ∀ b : k, (∀ x, ψ x = standardCharacter k (algebraMap k (Adeles k) b * x)) →
    ∀ (g : SchwartzMap (ArchRow k n) ℂ) (h : FinRow k n → ℂ),
      IsLocallyConstant h → HasCompactSupport h →
      let μ := (Measure.addHaar : Measure (FinRow k n))
      let A := archGramCharacter B b
      let D := finiteGramCharacter B ψ
      ((rowConstant k n : ℝ) : ℂ) * (phaseResponse volume A g * phaseResponse μ D h) =
        inversePhaseIntegral volume A g * inversePhaseIntegral μ D h

end Langlands.Endoscopy.LieGlobal
