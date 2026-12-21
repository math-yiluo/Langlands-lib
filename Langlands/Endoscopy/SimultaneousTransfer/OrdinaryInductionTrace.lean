import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest
import Langlands.JacquetLanglands.LocalCharacter
import Langlands.Representation.Aubert.General.Parabolic

noncomputable section

namespace Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart

open MeasureTheory HarmonicAnalysis JacquetLanglands Aubert.General

universe u v

/-- The ordinary character formula for the smooth normalized induction functor.
The radical has trivial inner modulus, so the normalizing character factors
through the Levi projection. -/
def OrdinaryInductionTraceStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [SecondCountableTopology G] [NonarchimedeanGroup G]
    {P M U : Subgroup G} [LocallyCompactSpace M]
    (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G)),
    IsUnimodularModulus U hU →
    ∀ (C : ParabolicChart (TwistedSpace.ofAut (MulEquiv.refl G))
        (TwistedSpace.ofAut (MulEquiv.refl M)))
      (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure],
      (∀ m, C.i m = m.val) → (∀ m, C.j m = m.val) → C.U = U →
      C.Iwasawa dg dm →
      (∀ m, (C.root m : ℂ) = (HaarModulus.closedHalfCharacter U hU M h.levi_le_normalizer m : ℂˣ)) →
      ∀ (σ : SmoothRep.{0,u,v} ℂ M) (hσ : IsAdmissible σ.representation)
        (hπ : IsAdmissible ((normalizedInductionFunctor h hU).obj σ).representation)
        (f : SchwartzBruhat G) (φ : SchwartzBruhat M),
        (∀ m, φ m = C.constant 1 f m) →
        Character.distribution dg _ hπ f = Character.distribution dm _ hσ φ

end Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart
