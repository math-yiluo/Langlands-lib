import Langlands.Endoscopy.Tempered.GenericCoefficientStatement
import Langlands.Endoscopy.Outer.WhittakerTraceStatement

/-! # A Whittaker trace calculation for a test in the other component -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker

universe g x v i

/-- Suppose the paired operator followed on its input by a group action
preserves each Whittaker functional. A combination detecting the group action
on the constituent lines then evaluates the intertwined distribution as the
Whittaker dimension, counting all multiplicities. -/
def PinnedTraceStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {X : Type x} [AddCommGroup X] [Module ℂ X] (R : Representation ℂ G X)
    (ha : IsAdmissible R) (T : R.IntertwiningMap R) (D : Splitting.{g,x,v,i} R)
    (ε : G) (U : Subgroup G) (χ : U →* ℂˣ),
    (∀ ℓ : functionals U χ R, ∀ y, ℓ.val (T (R ε y)) = ℓ.val y) →
    (∀ a, Outer.AtMostOne U χ (D.rep a)) →
    ∀ {n : ℕ} (b : Fin n → ℂ) (f : Fin n → SchwartzBruhat G),
      (∀ a, Outer.ActsBy ε U χ (D.rep a)
        (∑ k, b k * Character.distribution μ (D.rep a) (D.adm a) (f k))) →
      (∑ k, b k * BaseChange.twistedDistribution μ R ha T.toLinearMap (f k)) =
        (Module.finrank ℂ (functionals U χ R) : ℂ)

end Langlands.Endoscopy.Tempered
