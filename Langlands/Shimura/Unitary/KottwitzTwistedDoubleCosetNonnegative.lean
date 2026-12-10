import Langlands.Shimura.Unitary.KottwitzSphericalBaseChange
import Langlands.TraceFormula.TwistedOrbital
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Nonnegative twisted orbital integrals of double cosets -/

noncomputable section

open MeasureTheory
open Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.LevelHecke

namespace Langlands.Shimura.KottwitzLocal

/-- The twisted orbital integral of the characteristic function of a
compact open double coset is the complexification of a nonnegative real. -/
abbrev TwistedDoubleCosetNonnegativeStatement {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (K : CompactOpenLevel G) (g : G)
    (θ : G →* G) (δ : G)
    [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) : Prop :=
  let z := twistedOrbitalIntegral θ δ ν (complexHeckeFunction (doubleCoset K g))
  0 ≤ z.re ∧ z = Complex.ofReal z.re

theorem twistedDoubleCosetNonnegative {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (K : CompactOpenLevel G) (g : G)
    (θ : G →* G) (δ : G)
    [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) :
    TwistedDoubleCosetNonnegativeStatement K g θ δ ν := by
  let f : G → ℝ := fun x => ((doubleCoset K g : LevelHeckeAlgebra ℚ K.subgroup).1
    (x : G ⧸ K.subgroup) : ℝ)
  have hf : ∀ x, 0 ≤ f x := by
    intro x
    change 0 ≤ (((heckeElement ℚ K K g : G ⧸ K.subgroup →₀ ℚ) (x : G ⧸ K.subgroup)) : ℝ)
    rw [heckeElement_apply]
    split <;> norm_num
  have hcast : twistedOrbitFunction θ δ (complexHeckeFunction (doubleCoset K g)) =
      fun q => Complex.ofReal (twistedOrbitFunction θ δ f q) := by
    funext q
    refine Quotient.inductionOn q fun x => ?_
    simp [f, complexHeckeFunction]
  unfold TwistedDoubleCosetNonnegativeStatement twistedOrbitalIntegral
  simp only [hcast, integral_complex_ofReal, Complex.ofReal_re, and_true]
  refine integral_nonneg fun q => ?_
  exact Quotient.inductionOn q fun x => hf (x⁻¹ * δ * θ x)

end Langlands.Shimura.KottwitzLocal
