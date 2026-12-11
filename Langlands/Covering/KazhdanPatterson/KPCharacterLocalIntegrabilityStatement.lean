import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing

/-! # Characters of the Kazhdan–Patterson covers are locally integrable

The statement `KPCharacterLocalIntegrabilityStatement` of Harish-Chandra's local integrability
theorem for the Kazhdan–Patterson covers of `GL_r(F)`, in the form proved by Li for finite
central covers of reductive groups (*La formule des traces pour les revêtements de groupes
réductifs connexes II*, Théorème 4.3.2 and Corollaire 4.3.3): the distribution character of an
irreducible admissible representation of the cover is given by a locally integrable function,
that function is the character value at every element over a regular semisimple element, and
its product with `|D|^{1/2}` is locally bounded on the regular set.

The statement is not proved here. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Filter Topology HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection)
open Langlands.JacquetLanglands (IsRegularSemisimple HasCharacterValue)

attribute [local instance] Langlands.trivialCoefficientAction

/-- **Li, Théorème 4.3.2 and Corollaire 4.3.3, for the Kazhdan–Patterson covers.** Let `F` be a
nonarchimedean local field of characteristic zero containing `n` distinct `n`-th roots of unity,
`r ≥ 1`, `c` an integer, and `G̃` the Kazhdan–Patterson cover of `GL_r(F)` with twist `c`, built
from the Hilbert symbol or its inverse, with the topology of local splitting data `D` and its
Borel σ-algebra. For every irreducible admissible representation `ρ` of `G̃` on a complex vector
space there is a function `Θ : G̃ → ℂ` such that

1. for every Haar measure `μ` on `G̃`, `Θ` is locally integrable and the distribution character
   of `ρ` is `f ↦ ∫ f Θ dμ`;
2. at every element `g` whose image in `GL_r(F)` is regular semisimple, the character of `ρ` has
   the value `Θ g` (`HasCharacterValue`);
3. every element of `G̃` has a neighbourhood on whose elements over regular semisimple elements
   `|D(p g)|^{1/2} ‖Θ g‖` is bounded, where `|D|^{1/2}` is `kpWeylDiscriminantFactor`. -/
def KPCharacterLocalIntegrabilityStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ r : ℕ, 0 < r →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection G),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G.Extension := borel G.Extension
    haveI : BorelSpace G.Extension := ⟨rfl⟩
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G.Extension V)
      (hρ : IsAdmissible ρ), ρ.IsIrreducible →
    ∃ Θ : G.Extension → ℂ,
      (∀ (μ : Measure G.Extension) [μ.IsHaarMeasure],
        LocallyIntegrable Θ μ ∧
          ∀ f : SchwartzBruhat G.Extension,
            Character.distribution μ ρ hρ f = ∫ g, f g * Θ g ∂μ) ∧
      (∀ g : G.Extension, IsRegularSemisimple (projection G g) →
        HasCharacterValue ρ hρ g (Θ g)) ∧
      ∀ g : G.Extension, ∃ U ∈ 𝓝 g, ∃ C : ℝ, ∀ g' ∈ U,
        IsRegularSemisimple (projection G g') →
          kpWeylDiscriminantFactor (projection G g') * ‖Θ g'‖ ≤ C

end Langlands.KazhdanPatterson
