import Langlands.Covering.KazhdanPatterson.KPCoefficientDecay
import Langlands.Covering.KazhdanPatterson.KPEllipticTestFunction

/-! # Reduction of covered elliptic orthogonality to the coefficient trace identity -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands MeasureTheory _root_.Topology
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

/-- The trace pairing on a determinant window with the normalized conjugate coefficient
of a square-integrable representation having the same unitary central character. -/
def KPEllipticCoefficientTraceStatement : Prop :=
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
    ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ G.Extension V) (π : Representation ℂ G.Extension W)
      (hρ : IsSquareIntegrableModCenter ρ μZ) (_hπ : IsSquareIntegrableModCenter π μZ),
      ρ.IsIrreducible → π.IsIrreducible →
      (∀ (a : rootsOfUnity n F) (v : V), ρ (inl G a) v = (ε.val a : ℂ) • v) →
      (∀ (a : rootsOfUnity n F) (w : W), π (inl G a) w = (ε.val a : ℂ) • w) →
      ∀ (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π),
        cρ.character = cπ.character →
      ∀ Θρ : G.Extension → ℂ,
        (∀ g, IsRegularElliptic (projection G g) → HasCharacterValue ρ hρ.1 g (Θρ g)) →
      ∀ (μ : Measure G.Extension) [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
        kpWindowCentralMeasure G μ = μZ →
      ∀ (d : ℝ), IsCentralFormalDegree μZ π d →
      ∀ (v : W) (ℓ : SmoothDual π), ℓ.val v = 1 →
        let f := ellipticTestCoefficient π d v ℓ
        Integrable (fun g => kpEllipticCharacterCutoff G Θρ g *
          (kpDeterminantWindow G).indicator f g) μ ∧
        (∫ g, kpEllipticCharacterCutoff G Θρ g * (kpDeterminantWindow G).indicator f g ∂μ) =
          if Nonempty (ρ.Equiv π) then 1 else 0

/-- The normalized coefficient satisfies all the test function conditions once the
trace identity is known. -/
theorem kpEllipticTestFunction_of_coefficientTrace
    (hTrace : KPEllipticCoefficientTraceStatement) : KPEllipticTestFunctionStatement := by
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
  intro μZ _ V W _ _ _ _ ρ π hρ hπ hirρ hirπ hgenρ hgenπ cρ cπ hcent Θρ Θπ hΘρ hΘπ
  have := localSplit_secondCountableTopology G D
  have : SecondCountableTopology Q :=
    IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  obtain ⟨μ, hμ, hrμ, hwin⟩ := exists_haar_kpWindowCentralMeasure G D hr hn μZ
  obtain ⟨v, ℓ, hv⟩ := exists_normalized_ellipticTestCoefficient_pair π hπ.1 hirπ
  let d := kpCentralFormalDegree G D hn μZ π hπ hirπ
  have hd : IsCentralFormalDegree μZ π d :=
    isCentralFormalDegree_kpCentralFormalDegree G D hn μZ π hπ hirπ
  obtain ⟨hint, hval⟩ := hTrace F n hζ hn hA H hH r hr c hc ψ hψ D ε μZ ρ π hρ hπ
    hirρ hirπ hgenρ hgenπ cρ cπ hcent Θρ hΘρ μ hwin d hd v ℓ hv
  refine ⟨μ, ellipticTestCoefficient π d v ℓ, hμ, ?_,
    (continuous_ellipticTestCoefficient π d v ℓ hπ.1).measurable, hint, ?_, hval⟩
  · intro a g
    apply ellipticTestCoefficient_anti π d v ℓ _ (ε.val a) _ (hgenπ a) g
    apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ (NeZero.ne n)
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hA, map_one, Units.val_one]
  · intro g hg _
    rw [hwin]
    obtain ⟨U, hU, hγ, B, hB, hcont⟩ :=
      hasBoundedContinuousOrbitalAverage_of_kpSquareIntegrable G D hr hn hA ε μZ
        (SmoothRep.of π hπ.1.1) hgenπ hπ v ℓ g hg
    exact integral_ellipticTestCoefficient_centralConj π d v ℓ μZ hd hπ.1 hv (hΘπ g hg)
      μ U hU hγ B hB hcont

theorem kpEllipticOrthogonality_of_coefficientTrace
    (hLocal : KPCharacterLocalIntegrabilityStatement) (hTrace : KPEllipticCoefficientTraceStatement) :
    KPEllipticOrthogonalityStatement :=
  kpEllipticOrthogonality_of_testFunction hLocal (kpEllipticTestFunction_of_coefficientTrace hTrace)

end Langlands.KazhdanPatterson
