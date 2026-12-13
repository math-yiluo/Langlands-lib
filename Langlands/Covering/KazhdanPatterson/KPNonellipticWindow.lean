import Langlands.Covering.KazhdanPatterson.KPWeylIntegrationFormula
import Langlands.Covering.KazhdanPatterson.KPWindowWeylTerm
import Langlands.BaseChange.EllipticWeylIntegration

/-! # Vanishing of nonelliptic character pairings by covered Weyl integration -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Set BaseChange QuotientIntegration TraceFormula _root_.Topology
open NormalizedTwoCocycle.Extension (inl projection)
open JacquetLanglands (IsRegularSemisimple IsRegularElliptic)
open scoped Classical

attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The nonelliptic orbital vanishing condition at good regular elements, with
quotient measures compatible with Haar measure on the cover. -/
def HasZeroKPNonellipticOrbits {F : Type} [Field F] {r n : ℕ}
    (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    [TopologicalSpace G.Extension] [IsTopologicalGroup G.Extension]
    [MeasurableSpace G.Extension] [BorelSpace G.Extension]
    (μ : Measure G.Extension) (f : G.Extension → ℂ) : Prop :=
  ∀ t : G.Extension, IsRegularSemisimple (projection G t) →
    IsGoodCoverElement (projection G) t → ¬IsRegularElliptic (projection G t) →
    let C := twistedCentralizer (MonoidHom.id G.Extension) t
    ∀ (η : Measure C) [η.IsHaarMeasure] [η.IsMulRightInvariant]
      (ν : Measure (LeftQuotient C)), IsCompatible C μ η ν → orbitalIntegral t ν f = 0

/-- A genuine class function vanishing on elliptic points pairs to zero with a
windowed anti-genuine function satisfying nonelliptic orbital vanishing. -/
theorem integral_kpNonellipticWindow_eq_zero
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (r : ℕ) (hr : 0 < r) (c : ℤ)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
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
    letI : MeasurableSpace G.Extension := borel G.Extension
    haveI : BorelSpace G.Extension := ⟨rfl⟩
    ∀ (μ : Measure G.Extension) [μ.IsHaarMeasure] (χ f : G.Extension → ℂ),
      (∀ a g, χ (inl G a * g) = (ε.val a : ℂ) * χ g) →
      (∀ x g, χ (x⁻¹ * g * x) = χ g) →
      (∀ g, IsRegularElliptic (projection G g) → χ g = 0) →
      (∀ a g, f (inl G a * g) = ((ε.val a)⁻¹ : ℂˣ) * f g) →
      HasZeroKPNonellipticOrbits G μ f →
      Integrable (fun g => χ g * (kpDeterminantWindow G).indicator f g) μ →
      (∫ g, χ g * (kpDeterminantWindow G).indicator f g ∂μ) = 0 := by
  intro G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G.Extension := borel G.Extension
  have : BorelSpace G.Extension := ⟨rfl⟩
  intro μ _ χ f hg hcχ hell hf horb hi
  obtain ⟨S, hS⟩ := WeylTorus.exists_representativeSet F r
  let lift (T : WeylTorus F r) := T.val.comap (projection G)
  let (T : S) : LocallyCompactSpace (lift T.val) :=
    (show IsClosed (lift T.val : Set G.Extension) from
      T.val.isClosed_subgroup.preimage D.continuous_projection).locallyCompactSpace
  let μT : ∀ T : S, Measure (lift T.val) := fun _ => Measure.haar
  have hμT : ∀ T, (μT T).IsHaarMeasure := fun _ => by unfold μT; infer_instance
  obtain ⟨η, ν, hν, hw⟩ := kpWeylIntegrationFormula F n hζ hn hA H hH r hr c hc ψ hψ D ε μ S hS μT hμT
  let W := kpDeterminantWindow G
  have hfw : ∀ a g, W.indicator f (inl G a * g) = ((ε.val a)⁻¹ : ℂˣ) * W.indicator f g := by
    intro a g
    have he : inl G a * g ∈ W ↔ g ∈ W := by
      simp [W, kpDeterminantWindow, degreeWindow, kpDeterminantOrder]
    by_cases h : g ∈ W <;> simp [indicator, he, h, hf]
  obtain ⟨-, -, -, hsum⟩ := hw χ (W.indicator f) hg hcχ hfw hi
  rw [hsum]
  refine (tsum_congr fun T => ?_).trans tsum_zero
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans
    (integral_zero (α := lift T.val) (μ := μT T) (G := ℂ))
  dsimp only
  split_ifs with h
  · obtain ⟨hη, hηr, -, hcompat⟩ := hν T t h
    rw [orbitalIntegral_kpWindow_mul G t.val (ν T t) χ f hcχ]
    by_cases ht : t.val ∈ kpDeterminantWindow G
    · rw [indicator_of_mem ht]
      by_cases he : IsRegularElliptic (projection G t.val)
      · rw [hell _ he, zero_mul, mul_zero]
      · rw [horb _ h.1 h.2 he (η T t) (ν T t) hcompat, mul_zero, mul_zero]
    · rw [indicator_of_notMem ht, mul_zero]
  · rfl

end Langlands.KazhdanPatterson
