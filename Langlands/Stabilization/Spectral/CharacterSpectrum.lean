import Langlands.TraceFormula.TwistedDiscrete.HeightConcentration

/-! # Invariance of discrete spectral counts under a character of the heights -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe v

/-- A character trivial on the norm-one subgroup preserves the weak elliptic
rows in norm-one directions, the discrete eigenblocks at compact open levels
and their polynomial bounds. The spectral resolutions transfer unchanged. -/
def CharacterSpectrumStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    (hs : SmoothOfRelativeDimension d G.X.hom)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : Representation ℂ (AdelicGroupPoints F G) E) (χ : AdelicGroupPoints F G →* Circle),
    Continuous χ → (∀ g ∈ normOneSubgroup F G, χ g = 1) →
    let π := characterTwist ρ χ
    discretePart π = discretePart ρ ∧
    (∀ {n : ℕ} (X : Fin n → smoothModel F d), (∀ i, NormOneDirection hs (X i)) →
      (∀ y s, SmoothEigenrow hs X π y s ↔ SmoothEigenrow hs X ρ y s) ∧
      ∀ U : OpenSubgroup (FiniteAdelicGroupPoints F G),
        IsCompact (U : Set (FiniteAdelicGroupPoints F G)) →
        (∀ s, discreteEigenblock hs X π U s = discreteEigenblock hs X ρ U s) ∧
        ∀ C b, EigenrowBound hs X π U C b ↔ EigenrowBound hs X ρ U C b) ∧
    ∀ S : CountedDiscreteSpectrum hs ρ, ∃ T : CountedDiscreteSpectrum hs π,
      (⟨T.n, T.X⟩ : Σ n, Fin n → smoothModel F d) = ⟨S.n, S.X⟩ ∧
      ∀ U hU, (T.level U hU).block = (S.level U hU).block ∧
        (T.level U hU).C = (S.level U hU).C ∧ (T.level U hU).b = (S.level U hU).b

end Langlands.Stabilization.Spectral
