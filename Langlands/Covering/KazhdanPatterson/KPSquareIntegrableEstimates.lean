import Langlands.Covering.KazhdanPatterson.KPNonellipticCharacterCutoff
import Langlands.Covering.KazhdanPatterson.KPEllipticCoefficientTrace

/-! # Character bounds and nonelliptic vanishing sufficient for elliptic orthogonality -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands MeasureTheory _root_.Topology
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

/-- The window character bound and vanishing of the nonelliptic orbital integrals
of normalized conjugate coefficients for a genuine square-integrable representation. -/
def KPSquareIntegrableEstimatesStatement : Prop :=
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
      (∀ Θ : G.Extension → ℂ, IsCharacterFunction ρ hρ.1 Θ →
        (∀ g, IsRegularSemisimple (projection G g) → HasCharacterValue ρ hρ.1 g (Θ g)) →
        (∀ K : Set G.Extension, IsCompact K → HasKPCharacterBoundOn G Θ K) →
          HasKPCharacterBoundOn G Θ (kpDeterminantWindow G)) ∧
      (∀ (μ : Measure G.Extension) [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
        kpWindowCentralMeasure G μ = μZ →
        ∀ d : ℝ, IsCentralFormalDegree μZ ρ d →
        ∀ (v : V) (ℓ : SmoothDual ρ), ℓ.val v = 1 →
          HasZeroKPNonellipticOrbits G μ (ellipticTestCoefficient ρ d v ℓ))

/-- Use the character bound to compute the full trace pairing, then remove its
nonelliptic contribution by orbital vanishing. -/
theorem kpEllipticCoefficientTrace_of_squareIntegrableEstimates
    (hLocal : KPCharacterLocalIntegrabilityStatement)
    (hEst : KPSquareIntegrableEstimatesStatement) : KPEllipticCoefficientTraceStatement := by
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
  intro μZ _ V W _ _ _ _ ρ π hρ hπ hirρ hirπ hgenρ hgenπ cρ cπ hcent Θe hΘe
    μ _ _ hwin d hd v ℓ hv f
  obtain ⟨Θ, hchar, hΘ, hloc⟩ := hLocal F n hζ hn hA H hH r hr c hc ψ hψ D V ρ hρ.1 hirρ
  have hb := (hEst F n hζ hn hA H hH r hr c hc ψ hψ D ε μZ ρ hρ hirρ hgenρ).1
    Θ hchar hΘ (fun _ hK => hasKPCharacterBoundOn_of_isCompact G hloc hK)
  have horb := (hEst F n hζ hn hA H hH r hr c hc ψ hψ D ε μZ π hπ hirπ hgenπ).2
    μ hwin d hd v ℓ hv
  have hi := integrable_windowCharacterPairing G D hr hn ε π hgenπ μZ hπ μ Θ
    (hchar μ).1 hb d v ℓ
  have ht := integral_kpWindowCharacterPairing G D hn μZ μ hwin ρ π hρ hπ hirρ hirπ
    cρ cπ hcent Θ hchar d hd v ℓ hv hi
  have hf : ∀ a g, f (inl G a * g) = ((ε.val a)⁻¹ : ℂˣ) * f g := by
    intro a g
    apply ellipticTestCoefficient_anti π d v ℓ _ (ε.val a) _ (hgenπ a) g
    apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ (NeZero.ne n)
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hA, map_one, Units.val_one]
  obtain ⟨hie, he⟩ := integral_kpEllipticCharacterCutoff_eq_full F n hζ hn hA H hH r hr c hc ψ hψ
    D ε μ ρ hρ.1 hgenρ Θ Θe f hΘ hΘe hf horb hi
  exact ⟨hie, he.trans ht⟩

theorem kpEllipticOrthogonality_of_squareIntegrableEstimates
    (hLocal : KPCharacterLocalIntegrabilityStatement) (hEst : KPSquareIntegrableEstimatesStatement) :
    KPEllipticOrthogonalityStatement :=
  kpEllipticOrthogonality_of_coefficientTrace hLocal
    (kpEllipticCoefficientTrace_of_squareIntegrableEstimates hLocal hEst)

end Langlands.KazhdanPatterson
