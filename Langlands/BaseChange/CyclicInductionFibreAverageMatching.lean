import Langlands.BaseChange.CyclicInductionAlgebraMatching
import Langlands.BaseChange.ExactNormTwistedMatching
import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.BaseChange.WeightedOrbitalEquiv

/-! # Finite averaging of cyclic induction transfer functions

Finite averaging from the orbital invariance of Henniart–Herb, §4.4, Remark 2,
expressed for weighted transfer over a commutative algebra. The lower twisting
character of the normalizer cancels the change in the transfer factor.
See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Langlands.TraceFormula
  Langlands.JacquetLanglands _root_.Topology
open scoped BigOperators ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w

private theorem haar_map_of_finite_action
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {J : Type w} [Group J] [Finite J] (α : J → H ≃ₜ* H)
    (hone : ∀ h, α 1 h = h) (hmul : ∀ a b h, α (a * b) h = α a (α b h))
    (μ : Measure H) [μ.IsHaarMeasure] (b : J) : μ.map (α b) = μ := by
  obtain ⟨K, hK, hKnhds⟩ := exists_compact_mem_nhds (1 : H)
  let C := ⋃ a : J, (α a) ⁻¹' K
  have hC : IsCompact C :=
    isCompact_iUnion fun a => (α a).toHomeomorph.isCompact_preimage.mpr hK
  have hKC : K ⊆ C := fun h hh => Set.mem_iUnion.mpr ⟨1, by
    change α 1 h ∈ K
    rwa [hone]⟩
  have hCpos : μ C ≠ 0 := (measure_pos_of_mem_nhds μ (Filter.mem_of_superset hKnhds hKC)).ne'
  have hpre : (α b) ⁻¹' C = C := by
    ext h
    change (α b h ∈ ⋃ a, (α a) ⁻¹' K) ↔ (h ∈ ⋃ a, (α a) ⁻¹' K)
    simp only [Set.mem_iUnion, Set.mem_preimage, ← hmul]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a * b, ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a * b⁻¹, by simpa using ha⟩
  have : (μ.map (α b)).IsHaarMeasure := (α b).isHaarMeasure_map μ
  have hmap : (μ.map (α b)) C = μ C := by
    have hb : Measurable (α b : H → H) := (α b).continuous.measurable
    rw [Measure.map_apply hb hC.isClosed.measurableSet, hpre]
  have h := isMulLeftInvariant_eq_smul (μ.map (α b)) μ
  set c := haarScalarFactor (μ.map (α b)) μ
  have hc : (c : ℝ≥0∞) * μ C = 1 * μ C := by
    have he := congrArg (fun ν : Measure H => ν C) h
    simpa only [Measure.smul_apply, nnreal_smul_coe_apply, hmap, one_mul] using he.symm
  have hc' : c = 1 := by
    exact_mod_cast (ENNReal.mul_left_inj hCpos hC.measure_lt_top.ne).mp hc
  rw [h, hc', one_smul]

section Conjugation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem weightedOrbitalIntegral_map_conj (ω : G →* Circle) (g x : G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) g, ω c = 1)
    (hω' : ∀ c ∈ twistedCentralizer (MonoidHom.id G) (twistedConj (MonoidHom.id G) x g),
      ω c = 1)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) g))) (φ : G → ℂ) :
    weightedOrbitalIntegral ω (twistedConj (MonoidHom.id G) x g) hω'
        (ν.map (twistedOrbitQuotientConj (MonoidHom.id G) g x)) φ =
      (ω x : ℂ)⁻¹ * weightedOrbitalIntegral ω g hω ν φ := by
  let e := (twistedOrbitQuotientConj (MonoidHom.id G) g x).toMeasurableEquiv
  change (∫ q, weightedOrbitFunction ω _ hω' φ q ∂Measure.map e ν) =
    _ * ∫ q, weightedOrbitFunction ω g hω φ q ∂ν
  rw [integral_map_equiv e, ← integral_const_mul]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h t =>
    change (ω (x⁻¹ * t) : ℂ) * φ ((x⁻¹ * t)⁻¹ * (x⁻¹ * g * x) * (x⁻¹ * t)) =
      (ω x : ℂ)⁻¹ * ((ω t : ℂ) * φ (t⁻¹ * g * t))
    rw [show (x⁻¹ * t)⁻¹ * (x⁻¹ * g * x) * (x⁻¹ * t) = t⁻¹ * g * t by group]
    simp only [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv, mul_assoc]

end Conjugation

section Matching

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type v} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] {m d : ℕ}

set_option hygiene false in local notation "G" => GeneralLinear (m * d) F
set_option hygiene false in local notation "H" => GeneralLinear m E
local notation "C" => twistedCentralizer (MonoidHom.id H)

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]

private theorem areWeightedTransferMatching_comp
    (ι : H →* G) (hι : Continuous ι) (ω : G →* Circle) (Δ : H → ℂ)
    (μG : Measure G) [μG.IsMulLeftInvariant] (μH : Measure H)
    (α : H ≃ₜ* H) (hα : μH.map α = μH) (x : G)
    (hsquare : ∀ h, ι (α h) = twistedConj (MonoidHom.id G) x (ι h))
    (hΔ : ∀ h, IsRegularSemisimple (ι h) → Δ (α h) = (ω x : ℂ) * Δ h)
    (φ : G → ℂ) (f : H → ℂ)
    (hmatch : AreWeightedTransferMatching ι ω Δ μG μH φ f) :
    AreWeightedTransferMatching ι ω Δ μG μH φ (f ∘ α) := by
  classical
  intro γ hreg μTH _ _ μTG _ _ νH νG hνH hνG hmap
  let g := ι γ
  let g' := twistedConj (MonoidHom.id G) x g
  have hγ : ι (α γ) = g' := hsquare γ
  have hreg' : IsRegularSemisimple (ι (α γ)) := by
    rw [hγ]
    exact (isRegularSemisimple_conj_iff x g).2 hreg
  have hmatch' (z : G) (hz : ι (α γ) = z) :
      ∀ (μTH' : Measure (C (α γ))) [μTH'.IsHaarMeasure] [μTH'.IsMulRightInvariant]
        (μTG' : Measure (glCentralizer z)) [μTG'.IsHaarMeasure] [μTG'.IsMulRightInvariant]
        (νH' : Measure (LeftQuotient (C (α γ)))) (νG' : Measure (LeftQuotient (glCentralizer z))),
        IsCompatible (C (α γ)) μH μTH' νH' → IsCompatible (glCentralizer z) μG μTG' νG' →
        Measure.map (fun t : C (α γ) => ι t) μTH' =
          Measure.map (fun t : glCentralizer z => (t : G)) μTG' →
        Δ (α γ) * (if h : ∀ t ∈ glCentralizer z, ω t = 1 then
          weightedOrbitalIntegral ω z h νG' φ else 0) = orbitalIntegral (α γ) νH' f := by
    subst z
    exact hmatch (α γ) hreg'
  let eH := WeightedOrbitalEquiv.centralizerEquiv α γ
  let qH := WeightedOrbitalEquiv.quotientEquiv α γ
  let eG := twistedCentralizerConj (MonoidHom.id G) g x
  let qG := twistedOrbitQuotientConj (MonoidHom.id G) g x
  have : (μTH.map eH).IsHaarMeasure := eH.isHaarMeasure_map μTH
  have : (μTG.map eG).IsHaarMeasure := eG.isHaarMeasure_map μTG
  have : (μTH.map eH).IsMulRightInvariant := isMulRightInvariant_map eH μTH
  have : (μTG.map eG).IsMulRightInvariant := isMulRightInvariant_map eG μTG
  have hH := WeightedOrbitalEquiv.isCompatible_map α γ μH μTH νH hνH
  rw [hα] at hH
  have hG := isCompatible_map_twistedConj (MonoidHom.id G) g x μTG (μTG.map eG)
    μG rfl νG hνG
  let c : G → G := fun t => x⁻¹ * t * x
  have hc : Measurable c := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hιm (z : H) : Measurable (fun t : C z => ι t) :=
    (hι.comp continuous_subtype_val).measurable
  have heH : Measurable (eH : C γ → C (α γ)) := eH.continuous.measurable
  have heG : Measurable (eG : glCentralizer g → glCentralizer g') := eG.continuous.measurable
  have hmap' : Measure.map (fun t : C (α γ) => ι t) (μTH.map eH) =
      Measure.map (fun t : glCentralizer g' => (t : G)) (μTG.map eG) := by
    rw [Measure.map_map (hιm _) heH, Measure.map_map measurable_subtype_coe heG]
    rw [show (fun t : C (α γ) => ι t) ∘ eH = c ∘ (fun t : C γ => ι t) by
      funext t
      exact hsquare t]
    rw [show (fun t : glCentralizer g' => (t : G)) ∘ eG =
        c ∘ (fun t : glCentralizer g => (t : G)) by
      funext t
      exact twistedCentralizerConj_apply_coe (MonoidHom.id G) g x t]
    rw [← Measure.map_map hc (hιm _), ← Measure.map_map hc measurable_subtype_coe, hmap]
  have h := hmatch' g' hγ (μTH.map eH) (μTG.map eG) (νH.map qH) (νG.map qG) hH hG hmap'
  have hOrb := (integrable_and_twistedOrbitalIntegral_map_equiv α (MonoidHom.id H)
    (MonoidHom.id H) (fun _ => rfl) γ νH f).2
  change orbitalIntegral (α γ) (νH.map qH) f = orbitalIntegral γ νH (f ∘ α) at hOrb
  rw [hOrb, hΔ γ hreg] at h
  have hωeq : (∀ t ∈ glCentralizer g', ω t = 1) ↔ ∀ t ∈ glCentralizer g, ω t = 1 := by
    have hcω (t : glCentralizer g) : ω (eG t : G) = ω t := by
      rw [twistedCentralizerConj_apply_coe, map_mul, map_mul, map_inv]
      simp [mul_assoc]
    constructor
    · intro hω t ht
      exact (hcω ⟨t, ht⟩).symm.trans (hω _ (eG ⟨t, ht⟩).property)
    · intro hω t ht
      obtain ⟨s, hs⟩ := eG.surjective ⟨t, ht⟩
      exact (congrArg (fun z : glCentralizer g' => ω z) hs).symm.trans
        ((hcω s).trans (hω _ s.property))
  by_cases hω : ∀ t ∈ glCentralizer g, ω t = 1
  · have hω' := hωeq.2 hω
    change Δ γ * (if h : ∀ t ∈ glCentralizer g, ω t = 1 then
      weightedOrbitalIntegral ω g h νG φ else 0) = _
    rw [dite_eq_left hω, ← h, dite_eq_left hω',
      weightedOrbitalIntegral_map_conj ω g x hω hω' νG φ]
    have hx : (ω x : ℂ) ≠ 0 := Circle.coe_ne_zero _
    field_simp
  · have hω' := not_congr hωeq |>.2 hω
    change Δ γ * (if h : ∀ t ∈ glCentralizer g, ω t = 1 then
      weightedOrbitalIntegral ω g h νG φ else 0) = _
    rw [dite_eq_right hω, ← h, dite_eq_right hω']
    simp

/-- Averaging over a finite group of upper automorphisms preserves weighted transfer
when the normalizer action on the lower group accounts for the covariance of the transfer
factor. The regular orbit embedding supplies convergence of all the upper integrals. -/
def CyclicInductionFibreAverageMatchingStatement : Prop :=
  ∀ (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (E : Type v) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    (m d : ℕ) [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace G]
    [MeasurableSpace H] [BorelSpace H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    (J : Type w) [Group J] [Fintype J] (α : J → H ≃ₜ* H),
    (∀ h, α 1 h = h) → (∀ a b h, α (a * b) h = α a (α b h)) →
    ∀ (ι : H →* G), Continuous ι →
    ∀ (x : J → G), (∀ a h, ι (α a h) = twistedConj (MonoidHom.id G) (x a) (ι h)) →
    ∀ (ω : G →* Circle) (Δ : H → ℂ),
    (∀ a h, IsRegularSemisimple (ι h) → Δ (α a h) = (ω (x a) : ℂ) * Δ h) →
    (∀ h, IsRegularSemisimple (ι h) →
      IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id H) h id)) →
    ∀ (μG : Measure G) [μG.IsMulLeftInvariant] (μH : Measure H) [μH.IsHaarMeasure]
      (φ : G → ℂ) (f : H → ℂ),
    Continuous f → HasCompactSupport f → AreWeightedTransferMatching ι ω Δ μG μH φ f →
    let fAvg : H → ℂ := fun h => (Fintype.card J : ℂ)⁻¹ * ∑ a : J, f (α a h)
    Continuous fAvg ∧ HasCompactSupport fAvg ∧
      (∀ a h, fAvg (α a h) = fAvg h) ∧ AreWeightedTransferMatching ι ω Δ μG μH φ fAvg

theorem cyclicInductionFibreAverageMatching :
    CyclicInductionFibreAverageMatchingStatement.{u, v, w} := by
  classical
  intro F _ _ _ E _ _ _ m d _ _ _ _ _ _ _ J _ _ α hone hmul ι hι x hsquare ω Δ hΔ
    hclosed μG _ μH _ φ f hf hfc hmatch fAvg
  have hc (a : J) : Continuous (f ∘ α a) := hf.comp (α a).continuous
  have hcs (a : J) : HasCompactSupport (f ∘ α a) :=
    hfc.comp_isClosedEmbedding (α a).toHomeomorph.isClosedEmbedding
  refine ⟨continuous_const.mul (continuous_finsetSum _ fun a _ => hc a), ?_, ?_, ?_⟩
  · have hs : HasCompactSupport (∑ a : J, f ∘ α a) :=
      HasCompactSupport.finset_sum (fun a _ => hcs a)
    have he : fAvg = (Fintype.card J : ℂ)⁻¹ • (∑ a : J, f ∘ α a) := by
      ext h
      simp [fAvg, Finset.sum_apply, smul_eq_mul]
    rw [he]
    exact hs.smul_left
  · intro b h
    change _ * (∑ a : J, f (α a (α b h))) = _ * (∑ a : J, f (α a h))
    simp_rw [← hmul]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight b) (fun a => f (α a h))
  · have hm (a : J) : AreWeightedTransferMatching ι ω Δ μG μH φ (f ∘ α a) :=
      areWeightedTransferMatching_comp ι hι ω Δ μG μH (α a)
        (haar_map_of_finite_action α hone hmul μH a) (x a) (hsquare a) (hΔ a) φ f hmatch
    intro γ hreg μTH _ _ μTG _ _ νH νG hνH hνG hmap
    have := hνH.regular
    have hi (a : J) : Integrable (twistedOrbitFunction (MonoidHom.id H) γ (f ∘ α a)) νH :=
      integrable_twistedOrbitFunction_of_isClosedEmbedding _ γ (hclosed γ hreg) νH _
        (hc a) (hcs a)
    have horb : twistedOrbitFunction (MonoidHom.id H) γ fAvg =
        fun q => (Fintype.card J : ℂ)⁻¹ *
          ∑ a : J, twistedOrbitFunction (MonoidHom.id H) γ (f ∘ α a) q := by
      funext q
      induction q using Quotient.inductionOn with
      | h t => rfl
    change _ = ∫ q, twistedOrbitFunction (MonoidHom.id H) γ fAvg q ∂νH
    rw [horb, integral_const_mul, integral_finsetSum _ (fun a _ => hi a)]
    simp only [← show ∀ a : J, orbitalIntegral γ νH (f ∘ α a) =
      (∫ q, twistedOrbitFunction (MonoidHom.id H) γ (f ∘ α a) q ∂νH) from fun _ => rfl,
      ← hm _ γ hreg μTH μTG νH νG hνH hνG hmap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hn : (Fintype.card J : ℂ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Fintype.card_pos (α := J))
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end Matching

end Langlands.BaseChange
