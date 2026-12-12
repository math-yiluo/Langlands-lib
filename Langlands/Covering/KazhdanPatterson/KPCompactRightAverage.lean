import Langlands.Analysis.CompactHeightAverage
import Langlands.Covering.GenuineArchimedeanCompactIntegral
import Langlands.Covering.KazhdanPatterson.KPSectionOrbitCoordinates
import Langlands.Covering.KazhdanPatterson.KPEisensteinLimitEquivarianceKFiniteStatement

/-! # Right averages of inducing sections over compact subgroups -/

noncomputable section

set_option autoImplicit false

open Filter Set _root_.Topology MeasureTheory
open Langlands.Analysis.CompactHeightAverage Langlands.Global

universe u v w

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r} {f : E → ℂ}
  {B : Type w} [Group B] [TopologicalSpace B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [IsFiniteMeasure μ]
  {i : B →* E} (hi : Continuous i) (w : C(B, ℂ))

include hi in
omit [MeasurableSpace B] [BorelSpace B] in
theorem HasFiniteLevel.uniform_conjugation (hf : HasFiniteLevel p f) :
    ∀ᶠ y in 𝓝 (1 : E), AdelicGL.infinite K r (p y) = 1 →
      ∀ k : B, ∀ e, f (e * (i k)⁻¹ * y * i k) = f e := by
  obtain ⟨U, hU, hUo, hU1⟩ := mem_nhds_iff.mp hf
  let c (x : B × E) := (i x.1)⁻¹ * x.2 * i x.1
  have hc : Continuous c := ((hi.comp continuous_fst).inv.mul continuous_snd).mul
    (hi.comp continuous_fst)
  have hs : (univ : Set B) ×ˢ ({1} : Set E) ⊆ c ⁻¹' U := by
    rintro ⟨k,y⟩ ⟨-, hy⟩
    have he : y = 1 := hy
    simpa only [mem_preimage, c, he, mul_one, inv_mul_cancel] using hU1
  obtain ⟨V, O, _, hOo, hV, hO, hVO⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hUo.preimage hc) hs
  filter_upwards [hOo.mem_nhds (hO (mem_singleton 1))] with y hy hyinf k e
  have hky : c (k,y) ∈ U := hVO (show (k,y) ∈ V ×ˢ O from ⟨hV (mem_univ k), hy⟩)
  have he : AdelicGL.infinite K r (p (c (k,y))) = 1 := by
    simp only [c, map_mul, map_inv, hyinf, mul_one, inv_mul_cancel]
  simpa only [c, mul_assoc] using hU hky he e

include hi in
omit [BorelSpace B] [IsFiniteMeasure μ] in
theorem HasFiniteLevel.rightAverage (hf : HasFiniteLevel p f) :
    HasFiniteLevel p (rightAverage μ i w f) := by
  filter_upwards [hf.uniform_conjugation hi] with y hy hyinf e
  apply integral_congr_ae
  filter_upwards with k
  rw [show f (e * y * i k) = f (e * i k) from by
    simpa only [mul_inv_cancel_right] using hy hyinf k (e * i k)]

include hi in
theorem IsArchimedeanSmooth.rightAverage (hp : IsLocalHomeomorph p)
    (hf : IsArchimedeanSmooth p f) (hl : HasFiniteLevel p f) :
    IsArchimedeanSmooth p (rightAverage μ i w f) := by
  let φ (k : B) : E → ℂ := w k • (fun x => f (x * i k))
  apply archimedeanSmooth_integral μ hp φ (fun k => (hf.comp_mul_right (i k)).smul (w k))
  intro D
  obtain ⟨m, b, a, ha⟩ := ArchimedeanGL.envelopingConjugationSmoothCoefficients K r D
  let z (k : B) := AdelicGL.infinite K r (p (i k))
  have hz : Continuous z := (AdelicGL.infinite K r).continuous.comp (hp.continuous.comp hi)
  have he (k : B) (e : E) : Langlands.Covering.GenuineAutomorphic.envelopingDerivative p D (φ k) e = w k *
      ∑ j, (a j).val (z k)⁻¹ * Langlands.Covering.GenuineAutomorphic.envelopingDerivative p (b j) f (e * i k) := by
    have hcov := envelopingDerivative_comp_mul_right hp.isOpenMap hf
      (ArchimedeanGL.envelopingConjugation K r (z k)⁻¹ D) (i k) e
    rw [show AdelicGL.infinite K r (p (i k)) = z k from rfl,
      ArchimedeanGL.envelopingConjugation_inv, AlgEquiv.apply_symm_apply,
      ← ArchimedeanGL.envelopingConjugation_inv, ha (z k)⁻¹] at hcov
    unfold φ
    rw [envelopingDerivative_smul hp.isOpenMap D (w k) (hf.comp_mul_right _),
      Pi.smul_apply, smul_eq_mul, hcov]
    let J := envelopingDerivativeLinear hp.isOpenMap hf
    change w k * J (∑ j, (a j).val (z k)⁻¹ • b j) (e * i k) = _
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  simp only [he]
  apply (w.continuous.comp continuous_fst).mul
  apply continuous_finsetSum
  intro j _
  exact ((ArchimedeanGL.continuous K r (a j)).comp (hz.comp continuous_fst).inv).mul
    ((continuous_of_archimedeanSmooth_of_hasFiniteLevel hp
      (hf.envelopingDerivative hp.isOpenMap (b j)) (hl.envelopingDerivative hp hf (b j))).comp
      (continuous_snd.mul (hi.comp continuous_fst)))

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear Langlands.Global PrimitiveAdelicHeight
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- Compact right averaging preserves the smooth inducing space. -/
theorem rightAverage_mem_kpEisensteinSections
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : D.cocycle.Extension → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {B : Type v} [Group B] [TopologicalSpace B] [CompactSpace B]
    [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [IsFiniteMeasure μ]
    {i : B →* D.cocycle.Extension} (hi : letI := D.adelicTopology; Continuous i)
    (w : C(B, ℂ)) : rightAverage μ i w f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  obtain ⟨hi', ht⟩ := Submodule.mem_inf.mp hf
  obtain ⟨_, hs, hl, hm, hu⟩ :=
    (mem_borelInducedFunctions p U _ (kpPowerCenterPreimage_le_borelPreimage D c) ω f).mp hi'
  have hs' := hs.rightAverage μ hi w hp hl
  have hl' := hl.rightAverage μ hi w
  refine Submodule.mem_inf.mpr ⟨(mem_borelInducedFunctions p U _ _ ω _).mpr
    ⟨continuous_of_archimedeanSmooth_of_hasFiniteLevel hp hs' hl', hs', hl',
      fun m e => ?_, fun h x e => ?_⟩, ?_⟩
  · unfold rightAverage
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with k
    rw [mul_assoc, hm m]
    ring
  · apply integral_congr_ae
    filter_upwards with k
    rw [mul_assoc, hu h x]
  · apply (mem_rationalTorusInvariantFunctions σ _).mpr
    intro t e
    apply integral_congr_ae
    filter_upwards with k
    rw [mul_assoc, (mem_rationalTorusInvariantFunctions σ f).mp ht t]

end Langlands.KazhdanPatterson

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.Global.PrimitiveAdelicHeight

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] (p : E →* AdelicGL K r)

/-- The preimage of the product of the standard compact groups at all places. -/
def standardCompactPreimage : Subgroup E := (standardCompact K r).comap p

theorem infiniteCompactPreimage_le_standardCompactPreimage :
    infiniteCompactPreimage p ≤ standardCompactPreimage p := by
  intro x hx
  obtain ⟨k, hk, h⟩ := hx
  change AdelicGL.ofInfinite K r k = p x at h
  change p x ∈ standardCompact K r
  rw [← h, mem_standardCompact_iff, AdelicGL.infinite_ofInfinite, AdelicGL.finite_ofInfinite]
  exact ⟨hk, (FiniteAdelicGL.standardIntegral K r).one_mem⟩

variable [TopologicalSpace E] [IsTopologicalGroup E]

/-- At finite level, finiteness under the archimedean compact implies finiteness
under the preimage of the whole standard compact subgroup. -/
theorem finite_standardCompactPreimage (hp : IsLocalHomeomorph p)
    [CompactSpace (standardCompactPreimage p)] {f : E → ℂ} (hl : HasFiniteLevel p f)
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : infiniteCompactPreimage p =>
      fun x : E => f (x * k)))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : standardCompactPreimage p =>
      fun x : E => f (x * k))) := by
  classical
  let B := standardCompactPreimage p
  let V := Submodule.span ℂ (Set.range fun k : infiniteCompactPreimage p => fun x : E => f (x * k))
  let W (b : B) := V.map (Whittaker.rightTranslation ℂ E b)
  have hW (b : B) : ∀ᶠ k : B in 𝓝 b, (fun x : E => f (x * k)) ∈ W b := by
    let a (k : B) := (b : E)⁻¹ * k
    let t (k : B) := AdelicGL.infinite K r (p (a k))
    let q (k : B) := (AdelicGL.ofInfinite K r (t k))⁻¹ * p (a k)
    have ha : Continuous a := continuous_const.mul continuous_subtype_val
    have ht : Continuous t := (AdelicGL.infinite K r).continuous.comp (hp.continuous.comp ha)
    have hq : Continuous q := ((AdelicGL.ofInfinite K r).continuous.comp ht).inv.mul
      (hp.continuous.comp ha)
    have hb : q b = p 1 := by simp only [q, t, a, inv_mul_cancel, map_one, inv_one, mul_one]
    have hmem := hp.isOpenMap.image_mem_nhds hl
    rw [← hb] at hmem
    filter_upwards [hq.continuousAt.preimage_mem_nhds hmem] with k hk
    obtain ⟨y, hy, hyq⟩ := hk
    have hyinf : AdelicGL.infinite K r (p y) = 1 := by
      rw [hyq]
      simp only [q, map_mul, map_inv, AdelicGL.infinite_ofInfinite, t, inv_mul_cancel]
    have hz : a k * y⁻¹ ∈ infiniteCompactPreimage p := by
      have hak : p (a k) ∈ standardCompact K r := B.mul_mem (B.inv_mem b.2) k.2
      refine ⟨t k, ((mem_standardCompact_iff K r _).mp hak).1, ?_⟩
      change AdelicGL.ofInfinite K r (t k) = p (a k * y⁻¹)
      rw [map_mul, map_inv, hyq]
      simp [q, ← mul_assoc]
    let z : infiniteCompactPreimage p := ⟨_, hz⟩
    refine ⟨_, Submodule.subset_span (s := Set.range fun k : infiniteCompactPreimage p =>
      fun x : E => f (x * k)) ⟨z, rfl⟩, ?_⟩
    funext x
    change f (x * b * (a k * y⁻¹)) = f (x * k)
    rw [← hy hyinf (x * b * (a k * y⁻¹))]
    simp [a, mul_assoc]
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover
    (fun b => {k : B | (fun x : E => f (x * k)) ∈ W b}) hW
  have : ∀ b : s, FiniteDimensional ℂ (W b.val) := fun b => by unfold W; infer_instance
  have := Submodule.finiteDimensional_iSup (fun b : s => W b.val)
  apply Submodule.finiteDimensional_of_le (S₂ := ⨆ b : s, W b.val)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  have hk : k ∈ ⋃ b ∈ s, {k : B | (fun x : E => f (x * k)) ∈ W b} := by rw [hs]; trivial
  obtain ⟨b, hb, h⟩ := Set.mem_iUnion₂.mp hk
  exact (le_iSup (fun b : s => W b.val) ⟨b, hb⟩) h

end Langlands.Covering.GenuineAutomorphic
