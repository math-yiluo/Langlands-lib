import Langlands.Covering.KazhdanPatterson.KPWindowWeylTerm
import Langlands.Covering.KazhdanPatterson.KPCentralFormalDegree
import Langlands.Covering.KazhdanPatterson.KPEllipticTorusCompactWindow
import Langlands.Covering.KazhdanPatterson.KPWeylIntegrationFormulaStatement
import Langlands.BaseChange.EllipticWeylIntegration
import Langlands.BaseChange.OrdinaryWeylOrbit

/-! # The elliptic part of covered Weyl integration on a determinant window -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Set BaseChange QuotientIntegration TraceFormula _root_.Topology
open NormalizedTwoCocycle.Extension (inl projection)
open JacquetLanglands (IsRegularSemisimple IsRegularElliptic)
open scoped Classical

attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The good regular torus summand, with the orbital average taken on the central quotient. -/
def kpEllipticTorusAverage {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n r : ℕ}
    (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    [MeasurableSpace (G.Extension ⧸ Subgroup.center G.Extension)]
    (μQ : Measure (G.Extension ⧸ Subgroup.center G.Extension)) (χ f : G.Extension → ℂ)
    (T : WeylTorus F r) (t : T.val.comap (projection G)) : ℂ :=
  if IsRegularSemisimple (projection G t.val) ∧ IsGoodCoverElement (projection G) t.val then
    (WeylTorus.integrationWeight T ⟨projection G t.val, t.property⟩ : ℂ) * χ t.val *
      ∫ q, f (centralConj t.val q) ∂μQ
  else 0

/-- For an elliptically supported genuine class function and an anti-genuine function,
the determinant-window integral is a sum of normalized integrals on elliptic torus
quotients, provided the indicated averages descend measurably. -/
theorem kpEllipticWindowWeyl (hWeyl : KPWeylIntegrationFormulaStatement)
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
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    -- The preimage `T̃` of a maximal torus `T` of `GL_r(F)`.
    let lift : WeylTorus F r → Subgroup G.Extension := fun T => T.val.comap (projection G)
    -- The quotient `T̃ / Z(G̃)`.
    let QT : WeylTorus F r → Type := fun T =>
      lift T ⧸ (Subgroup.center G.Extension).subgroupOf (lift T)
    letI : ∀ T, MeasurableSpace (QT T) := fun _ => borel _
    haveI : ∀ T, BorelSpace (QT T) := fun _ => ⟨rfl⟩
    -- Elliptic tori: centralizers of regular elliptic elements.
    let IsElliptic : WeylTorus F r → Prop := fun T =>
      ∃ g, IsRegularElliptic g ∧ glCentralizer g = T.val
    letI : MeasurableSpace G.Extension := borel G.Extension
    haveI : BorelSpace G.Extension := ⟨rfl⟩
    ∀ (μ : Measure G.Extension) [μ.IsHaarMeasure] (S : Set (WeylTorus F r)),
      WeylTorus.IsRepresentativeSet S →
    ∀ (μT : ∀ T : S, Measure (lift T.val)), (∀ T, (μT T).IsHaarMeasure) →
    ∀ (νT : ∀ T : S, Measure (QT T.val)), (∀ T, (νT T).IsHaarMeasure) →
    ∀ χ f : G.Extension → ℂ,
      (∀ a g, χ (inl G a * g) = (ε.val a : ℂ) * χ g) →
      (∀ x g, χ (x⁻¹ * g * x) = χ g) →
      (∀ g, ¬IsRegularElliptic (projection G g) → χ g = 0) →
      (∀ a g, f (inl G a * g) = ((ε.val a)⁻¹ : ℂˣ) * f g) → Measurable f →
      Integrable (fun g => χ g * (kpDeterminantWindow G).indicator f g) μ →
    ∀ p : ∀ T : {T : S // IsElliptic T.val}, QT T.val.val → ℂ,
      (∀ T, Measurable (p T)) →
      (∀ T t, p T (QuotientGroup.mk t) =
        kpEllipticTorusAverage G (kpWindowCentralMeasure G μ) χ f T.val.val t) →
      (∫ g, χ g * (kpDeterminantWindow G).indicator f g ∂μ) =
        ∑' T : {T : S // IsElliptic T.val},
          ((νT T.val univ).toReal : ℂ)⁻¹ * ∫ q, p T q ∂νT T.val := by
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
  intro Q
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  intro lift QT
  let : ∀ T, MeasurableSpace (QT T) := fun _ => borel _
  have : ∀ T, BorelSpace (QT T) := fun _ => ⟨rfl⟩
  intro ell
  let : MeasurableSpace G.Extension := borel G.Extension
  have : BorelSpace G.Extension := ⟨rfl⟩
  intro μ _ S hS μT hμT νT hνT χ f hg hcχ hs hf hm hi p hmp hp
  have := localSplit_secondCountableTopology G D
  have : SecondCountableTopology Q :=
    IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  have hZ : IsClosed (Subgroup.center G.Extension : Set G.Extension) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : (kpWindowCentralMeasure G μ).IsHaarMeasure := isHaarMeasure_map_kpDeterminantWindow G D hr hn μ
  have := kpCentralQuotient_haar_isMulRightInvariant G D hn (kpWindowCentralMeasure G μ)
  have := Langlands.isInvInvariant_of_isMulRightInvariant (kpWindowCentralMeasure G μ)
  obtain ⟨η, ν, hν, hw⟩ := hWeyl F n hζ hn hA H hH r hr c hc ψ hψ D ε μ S hS μT hμT
  let W := kpDeterminantWindow G
  have hfw : ∀ a g, W.indicator f (inl G a * g) = ((ε.val a)⁻¹ : ℂˣ) * W.indicator f g := by
    intro a g
    have he : inl G a * g ∈ W ↔ g ∈ W := by
      simp [W, kpDeterminantWindow, degreeWindow, kpDeterminantOrder]
    by_cases h : g ∈ W <;> simp [indicator, he, h, hf]
  obtain ⟨-, -, -, hsum⟩ := hw χ (W.indicator f) hg hcχ hfw hi
  let good := fun g => IsRegularSemisimple (projection G g) ∧ IsGoodCoverElement (projection G) g
  let term (T : S) (t : lift T.val) := if good t.val then
      (WeylTorus.integrationWeight T.val ⟨projection G t.val, t.property⟩ : ℂ) *
        orbitalIntegral t.val (ν T t) (fun g => χ g * W.indicator f g) else 0
  let a (T : S) := ∫ t, term T t ∂μT T
  have hsub : Function.support a ⊆ {T : S | ell T.val} := by
    intro T hT
    by_contra hne
    apply hT
    have hz : term T = 0 := by
      funext t
      by_cases h : good t.val
      · have hx : ¬IsRegularElliptic (projection G t.val) := fun hx => hne
          ⟨_, hx, T.val.glCentralizer_eq_of_regularPoint ⟨⟨_, t.property⟩, h.1⟩⟩
        simp only [term, ite_eq_left h, W]
        rw [orbitalIntegral_kpWindow_mul G t.val (ν T t) χ f hcχ]
        by_cases ht : t.val ∈ kpDeterminantWindow G
        · rw [indicator_of_mem ht, hs _ hx, zero_mul, mul_zero]; rfl
        · rw [indicator_of_notMem ht, mul_zero]; rfl
      · simp [term, h]
    simp [a, hz]
  rw [hsum]
  change ∑' T : S, a T = _
  rw [← tsum_subtype_eq_of_support_subset hsub]
  apply tsum_congr
  intro T
  have hle : Subgroup.center G.Extension ≤ lift T.val.val :=
    fun _ hz => T.val.val.center_le (G.right_mem_center hz)
  have hclosed : IsClosed (lift T.val.val : Set G.Extension) :=
    T.val.val.isClosed_subgroup.preimage D.continuous_projection
  have hcompact : CompactSpace (QT T.val.val) := by
    obtain ⟨g, hreg, hT⟩ := T.property
    change CompactSpace ((T.val.val.val.comap (projection G)) ⧸
      (Subgroup.center G.Extension).subgroupOf (T.val.val.val.comap (projection G)))
    rw [← hT]
    exact compactSpace_ellipticTorusLift_centralQuotient G g D hn hA hr hreg
  have := hμT T.val
  have := hνT T.val
  have hterm := integral_kpWindowWeylTerm G D (lift T.val.val) hr hn hle hclosed hcompact μ
    (μT T.val) (νT T.val) (η T.val) (ν T.val) (fun t => good t.val)
    (fun t => (T.val.val.integrationWeight ⟨projection G t.val, t.property⟩ : ℂ))
    χ f (p T) (hν T.val) hcχ hm (hmp T) (by
      intro t
      rw [hp, kpEllipticTorusAverage]
      by_cases h : good t.val
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h])

  rw [← hterm]
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [term]
  by_cases h : good t.val
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

end Langlands.KazhdanPatterson
