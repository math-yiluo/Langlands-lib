import Langlands.Covering.KazhdanPatterson.KPRadicalIntegrability
import Langlands.Covering.KazhdanPatterson.KPSquareIntegrableEstimates

/-! # Reduction of elliptic orthogonality to character estimates -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands MeasureTheory _root_.Topology
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

/-- Uniformity on a determinant window of the discriminant bound for a genuine
irreducible square-integrable representation. -/
def KPWindowCharacterBoundStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ r : ℕ, 0 < r →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    letI : MeasurableSpace G.Extension := borel G.Extension
    haveI : BorelSpace G.Extension := ⟨rfl⟩
    ∀ (μZ : Measure Q) [μZ.IsHaarMeasure],
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G.Extension V)
      (hρ : IsSquareIntegrableModCenter ρ μZ), ρ.IsIrreducible →
      (∀ a v, ρ (inl G a) v = (ε.val a : ℂ) • v) →
      ∀ Θ : G.Extension → ℂ, IsCharacterFunction ρ hρ.1 Θ →
        (∀ g, IsRegularSemisimple (projection G g) → HasCharacterValue ρ hρ.1 g (Θ g)) →
        (∀ K : Set G.Extension, IsCompact K → HasKPCharacterBoundOn G Θ K) →
          HasKPCharacterBoundOn G Θ (kpDeterminantWindow G)

/-- The nonelliptic vanishing clause follows from square integrability alone
for the genuine representations in the statement. -/
theorem kpSquareIntegrableEstimates_of_windowCharacterBound
    (h : KPWindowCharacterBoundStatement) : KPSquareIntegrableEstimatesStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro Q
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let : MeasurableSpace G.Extension := borel G.Extension
  have : BorelSpace G.Extension := ⟨rfl⟩
  intro μZ _ V _ _ ρ hρ hir hgen
  refine ⟨h F n hζ hn hA H hH r hr c hc ψ hψ D ε μZ ρ hρ hir hgen, ?_⟩
  intro μ _ _ _ d _ v ℓ _
  exact hasZeroKPNonellipticOrbits_of_squareIntegrable G D hr hn ε μZ ρ hρ hgen μ d v ℓ

theorem kpEllipticOrthogonality_of_windowCharacterBound
    (hLocal : KPCharacterLocalIntegrabilityStatement) (h : KPWindowCharacterBoundStatement) :
    KPEllipticOrthogonalityStatement :=
  kpEllipticOrthogonality_of_squareIntegrableEstimates hLocal
    (kpSquareIntegrableEstimates_of_windowCharacterBound h)

end Langlands.KazhdanPatterson
