import Langlands.BaseChange.TwistedCharacter.Exactness
import Langlands.BaseChange.OpenSubgroupCliffordCharacter
import Langlands.HarmonicAnalysis.Distribution.Subspace
import Langlands.Representation.Hecke.IntegratedConvolution

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange

universe g v

/-- Extend a test by zero to the ambient group and move it to the left coset `rH`. -/
def cosetTest {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (H : Subgroup G) (hH : IsOpen (H : Set G)) (r : G) :
    SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G :=
  (Hecke.TestFunction.leftTranslate r).toLinearMap.comp (SchwartzBruhat.extendZero hH)

/-- Restriction to a coset inserts the representative on the right of the twisting
operator. The measure on the subgroup is the restriction of the ambient measure. -/
def CosetRestrictionStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) (hH : IsOpen (H : Set G)) [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure H) [ν.IsHaarMeasure], ν = μ.comap ((↑) : H → G) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
      (ha : IsAdmissible π) (hb : IsAdmissible (π.comp H.subtype)) (r : G)
      (A : Module.End ℂ V) (f : SchwartzBruhat H),
      twistedDistribution μ π ha A (cosetTest H hH r f) =
        twistedDistribution ν (π.comp H.subtype) hb (A ∘ₗ π r) f

end Langlands.Endoscopy.Tempered
