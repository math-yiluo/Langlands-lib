import Langlands.BaseChange.ArchimedeanParabolicOrbitalDescent
import Langlands.BaseChange.CyclicInductionGaloisCompatibility
import Langlands.Covering.KazhdanPatterson.KPArchSplitQuotient

/-! # Real parabolic coordinates on a regular centralizer quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open _root_.Topology GeneralLinear BaseChange TraceFormula QuotientIntegration JacquetLanglands
open Langlands.Archimedean (unitaryCompact)
open Langlands.Global.RankinSelbergGlobal
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator NNReal ENNReal
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance glBorel (k : ℕ) : MeasurableSpace (GeneralLinear k ℝ) := borel _
private local instance glBorelSpace (k : ℕ) : BorelSpace (GeneralLinear k ℝ) := ⟨rfl⟩
private local instance glSecondCountable (k : ℕ) : SecondCountableTopology (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
private local instance glLocallyCompact (k : ℕ) : LocallyCompactSpace (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.locallyCompactSpace

variable {n : ℕ} (B : BlockShape n)
local notation "G" => GeneralLinear n ℝ
local notation "K" => (unitaryCompact ℝ n)
local notation "M" => B.Levi ℝ
local notation "U" => B.unipotentRadical ℝ
local notation "A[" d "]" => twistedCentralizer (MonoidHom.id M) d
local notation "H[" d "]" => glCentralizer (B.leviEmbedding ℝ d)

/-- Parabolic coordinates given by a Levi coset, a radical element and an
orthogonal matrix. The ambient Levi element is regular semisimple. -/
def realParabolicOrbitChart (d : M) (hd : IsRegularSemisimple (B.leviEmbedding ℝ d)) :
    (LeftQuotient A[d] × U) × K → LeftQuotient H[d] := fun p =>
  parabolicOrbitalQuotientMap B K d (glCentralizer_le_leviSubgroup_of_isRegularSemisimple B d hd)
    (p.1.1, p.1.2, p.2)

theorem realParabolicOrbitChart_mk (d : M) (hd : IsRegularSemisimple (B.leviEmbedding ℝ d))
    (m : M) (u : U) (k : K) :
    realParabolicOrbitChart B d hd ((leftQuotientMap A[d] m, u), k) =
      leftQuotientMap H[d] (B.leviEmbedding ℝ m * (u.val.val * k.val)) := rfl

theorem continuous_realParabolicOrbitChart (d : M) (hd : IsRegularSemisimple (B.leviEmbedding ℝ d)) :
    Continuous (realParabolicOrbitChart B d hd) :=
  (continuous_parabolicOrbitalQuotientMap B K d
    (glCentralizer_le_leviSubgroup_of_isRegularSemisimple B d hd)).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

private theorem levi_product_haar : ∃ μ : Measure M, μ.IsHaarMeasure ∧ μ.IsMulRightInvariant := by
  let μ : ∀ i, Measure (GeneralLinear (B.size i) ℝ) := fun _ => Measure.haar
  have : ∀ i, (μ i).IsHaarMeasure := fun i => inferInstanceAs Measure.haar.IsHaarMeasure
  have : ∀ i, (μ i).IsMulRightInvariant := fun i => generalLinear_haar_rightInvariant ℝ _ (μ i)
  exact ⟨Measure.pi μ, inferInstance, inferInstance⟩

private theorem real_parabolic_haar (μM : Measure M) [μM.IsHaarMeasure]
    (μG : Measure G) [μG.IsHaarMeasure] (η : Measure U) [η.IsHaarMeasure]
    (κ : Measure K) [κ.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ μG = c • (μM.prod (η.prod κ)).map
      (fun p : M × (U × K) => B.leviEmbedding ℝ p.1 * (p.2.1.val.val * p.2.2.val)) := by
  let : LocallyCompactSpace U := B.unipotentRadicalLocallyCompactSpace ℝ
  let : SecondCountableTopology (B.parabolic ℝ) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨c,hc,hG,-⟩ := RealParabolicHaar.realParabolicHaar n B μG μM η κ
    inferInstance inferInstance inferInstance inferInstance
  refine ⟨c,hc,?_⟩
  have hcont : Continuous fun p : M × (U × K) =>
      B.leviEmbedding ℝ p.1 * (p.2.1.val.val * p.2.2.val) :=
    ((B.leviEmbeddingContinuous ℝ).continuous.comp continuous_fst).mul
      (((continuous_subtype_val.comp continuous_subtype_val).comp
        (continuous_fst.comp continuous_snd)).mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  rw [← Measure.prodAssoc_prod, Measure.map_map hcont.measurable MeasurableEquiv.prodAssoc.measurable]
  change μG = c • ((μM.prod η).prod κ).map (fun p : (M × U) × K =>
    B.leviEmbedding ℝ p.1.1 * (p.1.2.val.val * p.2.val))
  unfold RealParabolicHaar.leviRadicalOrthogonal at hG
  simpa only [mul_assoc] using hG

private theorem centralizer_haar (d : M) (hd : IsRegularSemisimple (B.leviEmbedding ℝ d))
    (e : A[d] ≃ₜ* H[d]) (μ : Measure A[d]) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant ∧ (μ.map e).IsMulRightInvariant := by
  have hc (x y : H[d]) : x * y = y * x :=
    Subtype.ext (commute_of_mem_glCentralizer_of_isRegularSemisimple hd x.property y.property).eq
  constructor
  · refine ⟨fun x => ?_⟩
    rw [show (· * x) = (x * ·) from funext (fun y => e.injective (by rw [map_mul,map_mul,hc])),
      map_mul_left_eq_self]
  · refine ⟨fun x => ?_⟩
    rw [show (· * x) = (x * ·) from funext (fun y => hc y x), map_mul_left_eq_self]

theorem measure_realParabolicOrbitChart (d : M) (hd : IsRegularSemisimple (B.leviEmbedding ℝ d))
    (ν : Measure (LeftQuotient H[d])) [ν.Regular] (hn : ν ≠ 0)
    (hi : ∀ g, MeasurePreserving (rightTranslate H[d] g) ν ν)
    (ρ : Measure (LeftQuotient A[d])) [ρ.Regular] (hr : ρ ≠ 0)
    (hj : ∀ a, MeasurePreserving (rightTranslate A[d] a) ρ ρ)
    (η : Measure U) [η.IsHaarMeasure] (κ : Measure K) [κ.IsHaarMeasure] :
    ∃ b : ℝ≥0, 0 < b ∧ ν = b • ((ρ.prod η).prod κ).map (realParabolicOrbitChart B d hd) := by
  have hA : IsClosed (A[d] : Set M) := isClosed_twistedCentralizer_id d
  have hH : IsClosed (H[d] : Set G) := isClosed_twistedCentralizer_id (B.leviEmbedding ℝ d)
  let : LocallyCompactSpace A[d] := hA.locallyCompactSpace
  let : LocallyCompactSpace H[d] := hH.locallyCompactSpace
  let : LocallyCompactSpace U := B.unipotentRadicalLocallyCompactSpace ℝ
  let : SecondCountableTopology A[d] := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology H[d] := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology (B.parabolic ℝ) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology (LeftQuotient A[d]) :=
    (leftQuotient_isOpenQuotientMap A[d]).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient A[d]) := leftQuotient_locallyCompactSpace A[d]
  obtain ⟨μM,hμM,hμM'⟩ := levi_product_haar B
  let μG : Measure G := Measure.haar
  let μA : Measure A[d] := Measure.haar
  have : μG.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  have : μG.IsMulRightInvariant := generalLinear_haar_rightInvariant ℝ n μG
  have : μA.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  let hC := glCentralizer_le_leviSubgroup_of_isRegularSemisimple B d hd
  let e := leviCentralizerEquiv B d hC
  obtain ⟨ha,hh⟩ := centralizer_haar B d hd e μA
  let μH := μA.map e
  have : μH.IsHaarMeasure := e.isHaarMeasure_map μA
  have : μH.IsMulRightInvariant := hh
  have : μM.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μM
  obtain ⟨ν₀,hν₀⟩ := compatibleMeasureExists H[d] hH μG μH
  obtain ⟨ρ₀,hρ₀⟩ := compatibleMeasureExists A[d] hA μM μA
  have := hν₀.regular
  have := hρ₀.regular
  obtain ⟨s,hs,hν⟩ := exists_pos_smul_eq_of_rightInvariant_quotient H[d] hH μH ν ν₀
    hn hν₀.nonzero hi hν₀.right_invariant
  obtain ⟨t,ht,hρ⟩ := exists_pos_smul_eq_of_rightInvariant_quotient A[d] hA μA ρ₀ ρ
    hρ₀.nonzero hr hρ₀.right_invariant hj
  obtain ⟨c,hc,hG⟩ := real_parabolic_haar B μM μG η κ
  let φ (p : U × K) : G := p.1.val.val * p.2.val
  have hφ : Continuous φ := ((continuous_subtype_val.comp continuous_subtype_val).comp
    continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hq : ν₀ = c • (ρ₀.prod (η.prod κ)).map (parabolicOrbitalQuotientMap B K d hC) :=
    quotientMeasure_eq_smul_map_product A[d] H[d] (B.leviEmbeddingContinuous ℝ) φ hA hH hφ
      e (fun _ => rfl) μM μG μA μH rfl (η.prod κ) ρ₀ ν₀ hρ₀ hν₀ c hG
  let s' : ℝ≥0 := ⟨s,hs.le⟩
  let t' : ℝ≥0 := ⟨t,ht.le⟩
  have hs' : 0 < s' := hs
  have ht' : 0 < t' := ht
  refine ⟨s' * c * t', mul_pos (mul_pos hs' hc) ht', ?_⟩
  rw [hν,hq,hρ,← Measure.prodAssoc_prod,Measure.map_map
    (continuous_parabolicOrbitalQuotientMap B K d hC).measurable MeasurableEquiv.prodAssoc.measurable]
  change ENNReal.ofReal s • c • (((ENNReal.ofReal t • ρ).prod η).prod κ).map
    (realParabolicOrbitChart B d hd) = _
  rw [Measure.prod_smul_left,Measure.prod_smul_left,Measure.map_smul _
    (continuous_realParabolicOrbitChart B d hd).measurable.aemeasurable,
    show ENNReal.ofReal s = (s' : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := s'),
    show ENNReal.ofReal t = (t' : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := t'), mul_smul, mul_smul]
  rfl

end Langlands.KazhdanPatterson
