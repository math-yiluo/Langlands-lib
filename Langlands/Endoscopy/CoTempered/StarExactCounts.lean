import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Representation.Smooth.FiniteLengthGrothendieckFunctor
import Langlands.Representation.Filtration.MultiplicityStatement

/-! # Multiplicity after an exact functor on an admissible object -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep CategoryTheory
universe g r h s b

/-- Count a prescribed target in the image of an admissible finite-length
object, from its counts on the simple constituents. -/
def StarExactCountsStatement : Prop :=
  ∀ (L : LocalGroup.{g}) {H : Type h} [Group H] [TopologicalSpace H]
    (Φ : SmoothRep.{0,g,r} ℂ L.X ⥤ SmoothRep.{0,h,s} ℂ H),
    PreservesFiniteLengthShortExact Φ →
    ∀ (A : SmoothRep.{0,g,r} ℂ L.X) (T : Rep.{b} ℂ H), A.IsAdmissible → A.HasFiniteLength →
    ∀ (f : L.Irr.{g,r} →₀ ℕ) (w : L.Irr.{g,r} → ℕ),
      (∀ π, HasJordanHolderMultiplicity A.obj (L.model π).obj (f π)) →
      (∀ π ∈ f.support, HasJordanHolderMultiplicity (Φ.obj (L.model π)).obj T (w π)) →
      HasJordanHolderMultiplicity (Φ.obj A).obj T (Finsupp.linearCombination ℕ w f)

end Langlands.Endoscopy.CoTempered
