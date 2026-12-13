import Langlands.Covering.KazhdanPatterson.KPEllipticCharacterCutoff
import Langlands.Covering.KazhdanPatterson.KPEllipticOrthogonalityStatement
import Langlands.Covering.KazhdanPatterson.KPWeylIntegrationFormula

/-! # A test function criterion for covered elliptic orthogonality -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)
open scoped Classical

attribute [local instance] trivialCoefficientAction

/-- A measurable anti-genuine function realizing the conjugate elliptic character by
orbital averaging and the equivalence indicator by integration against the first character. -/
def KPEllipticTestFunctionStatement : Prop :=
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
      (hρ : IsSquareIntegrableModCenter ρ μZ) (hπ : IsSquareIntegrableModCenter π μZ),
      ρ.IsIrreducible → π.IsIrreducible →
      (∀ (a : rootsOfUnity n F) (v : V), ρ (inl G a) v = (ε.val a : ℂ) • v) →
      (∀ (a : rootsOfUnity n F) (w : W), π (inl G a) w = (ε.val a : ℂ) • w) →
      ∀ (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π),
        cρ.character = cπ.character →
      ∀ Θρ Θπ : G.Extension → ℂ,
        (∀ g, IsRegularElliptic (projection G g) → HasCharacterValue ρ hρ.1 g (Θρ g)) →
        (∀ g, IsRegularElliptic (projection G g) → HasCharacterValue π hπ.1 g (Θπ g)) →
        ∃ (μ : Measure G.Extension) (f : G.Extension → ℂ), μ.IsHaarMeasure ∧
          (∀ a g, f (inl G a * g) = ((ε.val a)⁻¹ : ℂˣ) * f g) ∧ Measurable f ∧
          Integrable (fun g => kpEllipticCharacterCutoff G Θρ g *
            (kpDeterminantWindow G).indicator f g) μ ∧
          (∀ g, IsRegularElliptic (projection G g) → IsGoodCoverElement (projection G) g →
            (∫ q, f (centralConj g q) ∂kpWindowCentralMeasure G μ) = star (Θπ g)) ∧
          (∫ g, kpEllipticCharacterCutoff G Θρ g * (kpDeterminantWindow G).indicator f g ∂μ) =
            if Nonempty (ρ.Equiv π) then 1 else 0

/-- The test function criterion and local character bounds imply the elliptic relations. -/
theorem kpEllipticOrthogonality_of_testFunction
    (hLocal : KPCharacterLocalIntegrabilityStatement) (hTest : KPEllipticTestFunctionStatement) :
    KPEllipticOrthogonalityStatement := by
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
  intro lift QT
  let : ∀ T, MeasurableSpace (QT T) := fun _ => borel _
  have : ∀ T, BorelSpace (QT T) := fun _ => ⟨rfl⟩
  intro ell good μZ _ S hS ν hν V W _ _ _ _ ρ π hρ hπ hirρ hirπ hgenρ hgenπ cρ cπ hcent Θρ Θπ hΘρ hΘπ
  let : MeasurableSpace G.Extension := borel G.Extension
  have : BorelSpace G.Extension := ⟨rfl⟩
  let p := ellipticTorusCharacterProducts (projection G) (projection_surjective G)
    S cρ cπ hcent Θρ Θπ hΘρ hΘπ
  obtain ⟨hfin, hp, hi⟩ := kpEllipticTorusClauses_of_characterLocalIntegrability hLocal
    F n hζ hn hA H hH r hr c hc ψ hψ D ε S hS ν hν ρ π hρ.1 hπ.1 hirρ hirπ
    hgenρ cρ cπ hcent Θρ Θπ hΘρ hΘπ
  refine ⟨hfin, p, hp, hi, ?_⟩
  obtain ⟨μ, f, hμ, hf, hm, hint, horb, htrace⟩ := hTest F n hζ hn hA H hH r hr c hc ψ hψ D ε
    μZ ρ π hρ hπ hirρ hirπ hgenρ hgenπ cρ cπ hcent Θρ Θπ hΘρ hΘπ
  let (T : S) : LocallyCompactSpace (lift T.val) :=
    (show IsClosed (lift T.val : Set G.Extension) from
      T.val.isClosed_subgroup.preimage D.continuous_projection).locallyCompactSpace
  let μT : ∀ T : S, Measure (lift T.val) := fun _ => Measure.haar
  have hμT : ∀ T, (μT T).IsHaarMeasure := fun _ => by unfold μT; infer_instance
  have hmp : ∀ T : {T : S // ell T.val}, Measurable (p T) := by
    intro T
    let : MeasurableSpace (QT T.val.val) := borel _
    have : BorelSpace (QT T.val.val) := ⟨rfl⟩
    exact measurable_ellipticTorusCharacterProduct (projection G) (projection_surjective G)
      T.val.val cρ cπ hcent Θρ Θπ hΘρ hΘπ D.continuous_projection
  have hw := kpEllipticWindowWeyl kpWeylIntegrationFormula F n hζ hn hA H hH r hr c hc ψ hψ D ε
    μ S hS μT hμT ν hν (kpEllipticCharacterCutoff G Θρ) f
    (kpEllipticCharacterCutoff_genuine G ε hgenρ Θρ hΘρ)
    (kpEllipticCharacterCutoff_conj G Θρ hΘρ) (kpEllipticCharacterCutoff_zero G Θρ)
    hf hm hint p hmp (fun T => ellipticTorusCharacterProduct_eq_kpEllipticTorusAverage G hr
      T.val.val T.property ε hgenρ cρ cπ hcent Θρ Θπ hΘρ hΘπ (kpWindowCentralMeasure G μ) f horb)
  exact hw.symm.trans htrace

end Langlands.KazhdanPatterson
