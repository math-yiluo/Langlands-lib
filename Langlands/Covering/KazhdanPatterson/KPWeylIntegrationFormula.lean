import Langlands.Covering.KazhdanPatterson.KPWeylIntegrationFormulaStatement
import Langlands.BaseChange.WeylIntegrationFormula
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Group.OpenHomLeftQuotient

/-! # Weyl integration on a Kazhdan–Patterson covering -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory _root_.Topology Filter Set
open NormalizedTwoCocycle.Extension
open Langlands.JacquetLanglands (IsRegularSemisimple)
open Langlands.TraceFormula Langlands.BaseChange Langlands.QuotientIntegration
open scoped Classical ENNReal NNReal

attribute [local instance] Langlands.trivialCoefficientAction
attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private theorem isMulRightInvariant_of_haar_pushforward
    {E B : Type*} [Group E] [Group B] [TopologicalSpace E] [TopologicalSpace B]
    [IsTopologicalGroup E] [IsTopologicalGroup B] [LocallyCompactSpace E]
    [LocallyCompactSpace B] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [BorelSpace B]
    (p : E →* B) (hp : Continuous p) (μ : Measure E) [μ.IsHaarMeasure]
    [(μ.map p).IsHaarMeasure] [(μ.map p).IsMulRightInvariant] : μ.IsMulRightInvariant := by
  constructor
  intro x
  let β := μ.map p
  let c := Measure.modularCharacter x
  have hscale : μ.map (· * x) = c • μ := ModularCharacter.map_mul_right_eq_smul μ x
  have hcomp : p ∘ (· * x) = (· * p x) ∘ p := funext fun y => map_mul p y x
  have hmap := congrArg (Measure.map p) hscale
  rw [Measure.map_map hp.measurable (measurable_mul_const x), hcomp,
    ← Measure.map_map (measurable_mul_const (p x)) hp.measurable,
    map_mul_right_eq_self, Measure.map_smul c hp.measurable.aemeasurable] at hmap
  let K : TopologicalSpace.PositiveCompacts B := Classical.arbitrary _
  have hK0 : β K ≠ 0 := (Measure.measure_pos_of_nonempty_interior β K.interior_nonempty).ne'
  have hKtop : β K ≠ ∞ := K.isCompact.measure_lt_top.ne
  have hK := congrArg (fun m : Measure B => m K) hmap
  change β K = (c : ℝ≥0∞) * β K at hK
  have hc : c = 1 := ENNReal.coe_inj.mp ((ENNReal.mul_left_inj hK0 hKtop).mp
    (hK.symm.trans (one_mul (β K)).symm))
  simpa only [hc, one_smul] using hscale

private theorem integrable_of_comp_with_countable_kernel
    {E B : Type*} [Group E] [Group B] [MeasurableSpace E] [MeasurableSpace B]
    [MeasurableMul E] [StandardBorelSpace E] [MeasurableSpace.CountablySeparated B]
    (p : E →* B) [Countable p.ker] (hp : Measurable p) (hs : Function.Surjective p)
    (μ : Measure E) [μ.IsMulLeftInvariant] {f : B → ℂ}
    (hf : Integrable (f ∘ p) μ) : Integrable f (μ.map p) := by
  let g := hf.aestronglyMeasurable.mk (f ∘ p)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp hf.aestronglyMeasurable.ae_eq_mk)
  let A := p '' N
  have hpre : p ⁻¹' A = ⋃ k : p.ker, (fun x => k.val * x) ⁻¹' N := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      let k : p.ker := ⟨y * x⁻¹, by simp only [MonoidHom.mem_ker, map_mul, map_inv, hyx,
        mul_inv_cancel]⟩
      exact mem_iUnion.mpr ⟨k, by simpa only [mem_preimage, k, inv_mul_cancel_right] using hy⟩
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact ⟨k.val * x, hk, by rw [map_mul, MonoidHom.mem_ker.mp k.property, one_mul]⟩
  have hAm : MeasurableSet A := (hp.measurableSet_preimage_iff_of_surjective hs).mp (by
    rw [hpre]
    exact MeasurableSet.iUnion fun k => hNm.preimage (measurable_const_mul k.val))
  have hA0 : μ.map p A = 0 := by
    rw [Measure.map_apply hp hAm, hpre, measure_iUnion_null_iff]
    exact fun k => ((measurePreserving_mul_left μ k.val).measure_preimage hNm.nullMeasurableSet).trans hN0
  let f' := Aᶜ.indicator f
  have heq : f' ∘ p = (p ⁻¹' A)ᶜ.indicator g := by
    funext x
    by_cases hx : p x ∈ A
    · simp [f', indicator_of_notMem, hx]
    · have hfg : f (p x) = g x := by
        by_contra hne
        exact hx ⟨x, hN hne, rfl⟩
      simpa [f', indicator_of_mem, hx] using hfg
  have hf' : Measurable f' := (hp.measurable_comp_iff_of_surjective hs).mp
    (heq ▸ hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator (hAm.preimage hp).compl)
  have hfmeas : AEStronglyMeasurable f (μ.map p) := hf'.aestronglyMeasurable.congr
    ((measure_eq_zero_iff_ae_notMem.mp hA0).mono fun y hy => indicator_of_mem hy (f := f))
  exact (integrable_map_measure hfmeas hp.aemeasurable).mpr hf

private theorem map_compatible_quotient
    {E B : Type*} [Group E] [Group B] [TopologicalSpace E] [TopologicalSpace B]
    [IsTopologicalGroup E] [IsTopologicalGroup B] [T2Space E] [T2Space B]
    [LocallyCompactSpace E] [LocallyCompactSpace B]
    [SecondCountableTopology E] [SecondCountableTopology B]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [BorelSpace B]
    (p : E →* B) (hp : Continuous p) (ho : IsOpenMap p)
    (K : Subgroup B) (hK : IsClosed (K : Set B)) (H : Subgroup E) (hH : H = K.comap p)
    (hs : ∀ b : B, ∃ x : E, b * (p x)⁻¹ ∈ K)
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts (μ.map p)]
    (η : Measure H) [η.IsMulRightInvariant] [IsFiniteMeasureOnCompacts η]
    (η' : Measure K) [η'.IsMulRightInvariant] [η'.IsHaarMeasure]
    (hη' : η'.map Subtype.val = η.map (p ∘ Subtype.val))
    (ν : Measure (LeftQuotient H)) (ν' : Measure (LeftQuotient K))
    (hν : IsCompatible H μ η ν) (hν' : IsCompatible K (μ.map p) η' ν') :
    ν.map (leftQuotientHomeomorphOfOpenHom p H K hH hp ho hs) = ν' := by
  subst H
  let q := p.subgroupComap K
  have hq : Measurable q := ((hp.comp continuous_subtype_val).subtype_mk _).measurable
  have hη : η.map q = η' := by
    apply (MeasurableEmbedding.subtype_coe hK.measurableSet).map_injective
    calc
      (η.map q).map Subtype.val = η.map (Subtype.val ∘ q) :=
        Measure.map_map measurable_subtype_coe hq
      _ = η'.map Subtype.val := hη'.symm
  obtain ⟨ρ, -, hρ, -⟩ := exists_continuous_isNormalizingFunction K hK η'
  have hρp : IsNormalizingFunction (K.comap p) η (fun x => (ρ (p x) : ℝ≥0∞)) := by
    refine ⟨hρ.measurable.comp hp.measurable, fun x => ?_⟩
    calc
      ∫⁻ h : K.comap p, (ρ (p (h.val * x)) : ℝ≥0∞) ∂η =
          ∫⁻ h : K, (ρ (h.val * p x) : ℝ≥0∞) ∂η.map q := by
        simp only [map_mul]
        exact (lintegral_map (f := fun h : K => (ρ (h.val * p x) : ℝ≥0∞))
          (hρ.measurable.comp (continuous_subtype_val.mul_const (p x)).measurable) hq).symm
      _ = 1 := by rw [hη]; exact hρ.lintegral_eq_one (p x)
  let e := leftQuotientHomeomorphOfOpenHom p (K.comap p) K rfl hp ho hs
  apply Measure.ext_of_lintegral
  intro f hf
  calc
    ∫⁻ y, f y ∂ν.map e = ∫⁻ x, f (e x) ∂ν := lintegral_map hf e.continuous.measurable
    _ = ∫⁻ x, f (leftQuotientMap K (p x)) * (ρ (p x) : ℝ≥0∞) ∂μ :=
      hν.lintegral_eq_lintegral_mul_comp (hK.preimage hp) hρp (hf.comp e.continuous.measurable)
    _ = ∫⁻ y, f (leftQuotientMap K y) * (ρ y : ℝ≥0∞) ∂μ.map p :=
      (lintegral_map ((hf.comp (leftQuotient_isOpenQuotientMap K).continuous.measurable).mul
        hρ.measurable) hp.measurable).symm
    _ = ∫⁻ y, f y ∂ν' := (hν'.lintegral_eq_lintegral_mul_comp hK hρ hf).symm

private theorem centralizer_eq_comap_of_good
    {E B : Type*} [Group E] [Group B] (p : E →* B) {t : E} (ht : IsGoodCoverElement p t) :
    twistedCentralizer (MonoidHom.id E) t =
      (twistedCentralizer (MonoidHom.id B) (p t)).comap p := by
  rw [twistedCentralizer_id, twistedCentralizer_id]
  ext x
  simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => (show Commute x t from h).map p, ht x⟩

private theorem genuine_eq_zero_of_not_good
    {B A : Type*} [Group B] [CommGroup A] (σ : CentralTwoCocycle B A)
    (ε : FaithfulCoefficientCharacter A) (χ : σ.Extension → ℂ)
    (hχ : ∀ a g, χ (inl σ a * g) = (ε.val a : ℂ) * χ g)
    (hinv : ∀ x g, χ (x⁻¹ * g * x) = χ g) {t : σ.Extension}
    (ht : ¬ IsGoodCoverElement (projection σ) t) : χ t = 0 := by
  unfold IsGoodCoverElement at ht
  push Not at ht
  obtain ⟨x, hx, hn⟩ := ht
  have hker : (x⁻¹ * t * x) * t⁻¹ ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
      hx.inv_mul_cancel, mul_inv_cancel]
  rw [← range_inl_eq_ker_projection] at hker
  obtain ⟨a, ha⟩ := hker
  have hconj : x⁻¹ * t * x = inl σ a * t := by rw [ha, inv_mul_cancel_right]
  have ha1 : a ≠ 1 := by
    intro h
    rw [h, map_one, one_mul] at hconj
    apply hn
    have hc : x ∈ twistedCentralizer (MonoidHom.id σ.Extension) t := hconj
    rwa [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at hc
  have hε : (ε.val a : ℂ) ≠ 1 := by
    intro h
    exact ha1 (ε.property (Units.ext (by simpa only [map_one, Units.val_one] using h)))
  have hχt : (ε.val a : ℂ) * χ t = χ t := by rw [← hχ, ← hconj, hinv]
  exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hχt, sub_self] :
    ((ε.val a : ℂ) - 1) * χ t = 0)).resolve_left (sub_ne_zero.mpr hε)

private theorem transportOrbitalMeasures
    {E B : Type*} [Group E] [Group B] [TopologicalSpace E] [TopologicalSpace B]
    [IsTopologicalGroup E] [IsTopologicalGroup B] [T2Space E] [T2Space B]
    [LocallyCompactSpace E] [LocallyCompactSpace B]
    [SecondCountableTopology E] [SecondCountableTopology B]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [BorelSpace B]
    (p : E →* B) (hp : Continuous p) (ho : IsOpenMap p) (hs : Function.Surjective p)
    (t : E) (H : Subgroup E) (hH : H = twistedCentralizer (MonoidHom.id E) t)
    (hcomap : H = (twistedCentralizer (MonoidHom.id B) (p t)).comap p)
    (hK : IsClosed (twistedCentralizer (MonoidHom.id B) (p t) : Set B))
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts (μ.map p)]
    (η : Measure H) [η.IsMulRightInvariant] [η.IsHaarMeasure]
    (ν : Measure (LeftQuotient H)) (hν : IsCompatible H μ η ν)
    (η' : Measure (twistedCentralizer (MonoidHom.id B) (p t)))
    [rightInvariant' : η'.IsMulRightInvariant] [haar' : η'.IsHaarMeasure]
    (ν' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id B) (p t))))
    (hη' : η'.map Subtype.val = η.map (p ∘ Subtype.val))
    (hν' : IsCompatible (twistedCentralizer (MonoidHom.id B) (p t)) (μ.map p) η' ν') :
    ∃ (ηC : Measure (twistedCentralizer (MonoidHom.id E) t))
      (νC : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id E) t))),
      (∃ (_ : ηC.IsHaarMeasure) (_ : ηC.IsMulRightInvariant),
        ηC.map Subtype.val = η.map Subtype.val ∧
        IsCompatible (twistedCentralizer (MonoidHom.id E) t) μ ηC νC) ∧
      ∀ f : B → ℂ,
        (Integrable (twistedOrbitFunction (MonoidHom.id B) (p t) f) ν' ↔
          Integrable (twistedOrbitFunction (MonoidHom.id E) t (f ∘ p)) νC) ∧
        orbitalIntegral t νC (f ∘ p) = orbitalIntegral (p t) ν' f := by
  subst H
  refine ⟨η, ν, ⟨inferInstance, inferInstance, rfl, hν⟩, ?_⟩
  let K := twistedCentralizer (MonoidHom.id B) (p t)
  have hcover (b : B) : ∃ x : E, b * (p x)⁻¹ ∈ K := by
    obtain ⟨x, rfl⟩ := hs b
    exact ⟨x, by simpa only [mul_inv_cancel] using K.one_mem⟩
  let e := leftQuotientHomeomorphOfOpenHom p _ K hcomap hp ho hcover
  have he : ν.map e = ν' :=
    map_compatible_quotient p hp ho K hK _ hcomap hcover μ η η' hη' ν ν' hν hν'
  intro f
  have hf : twistedOrbitFunction (MonoidHom.id E) t (f ∘ p) =
      twistedOrbitFunction (MonoidHom.id B) (p t) f ∘ e := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change f (p (x⁻¹ * t * x)) = f ((p x)⁻¹ * p t * p x)
      rw [map_mul, map_mul, map_inv]
  constructor
  · rw [hf, ← he]
    exact integrable_map_equiv e.toMeasurableEquiv _
  · simp only [orbitalIntegral, twistedOrbitalIntegral]
    rw [hf, ← he]
    exact (integral_map_equiv e.toMeasurableEquiv _).symm

/-- Weyl integration for the product of a genuine class function and an anti-genuine
function on the Kazhdan–Patterson cover, with the supplied Haar measures. -/
theorem kpWeylIntegrationFormula : KPWeylIntegrationFormulaStatement := by
  classical
  intro F _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ σ D ε lift isGoodRegular μ _ S hS μT hμT
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ := LocalFieldTopology.t2Space F
  let _ := LocalFieldTopology.generalLinear_t2Space F r
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : T2Space σ.Extension := D.t2Space
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : MeasurableSpace σ.Extension := borel σ.Extension
  let _ : BorelSpace σ.Extension := ⟨rfl⟩
  borelize (GeneralLinear r F)
  let _ := LocalFieldTopology.generalLinear_secondCountableTopology F r
  let p := projection σ
  let _ : Finite p.ker := finite_ker_projection σ hn
  let _ : SecondCountableTopology σ.Extension := D.secondCountableTopology (projection_surjective σ)
  have hp : Continuous p := D.continuous_projection
  have ho : IsOpenMap p := D.isOpenMap_projection
  have hs : Function.Surjective p := projection_surjective σ
  have hproper : IsProperMap p := isProperMap_projection σ D hn
  let μB := μ.map p
  let _ : μB.IsHaarMeasure := Measure.isHaarMeasure_map μ p hp hs
    (isProperMap_iff_tendsto_cocompact.mp hproper).2
  let _ : μB.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μB
  let _ : μB.IsMulRightInvariant := generalLinear_haar_rightInvariant F r μB
  let _ : μ.IsMulRightInvariant := isMulRightInvariant_of_haar_pushforward p hp μ
  let _ : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let pT (T : S) : lift T.val →* T.val.val := p.subgroupComap T.val.val
  let μBT (T : S) := (μT T).map (pT T)
  have hclosed (T : S) : IsClosed (lift T.val : Set σ.Extension) :=
    T.val.isClosed_val.preimage hp
  let _ (T : S) : LocallyCompactSpace (lift T.val) := (hclosed T).locallyCompactSpace
  let _ (T : S) : LocallyCompactSpace T.val.val := T.val.isClosed_val.locallyCompactSpace
  let _ (T : S) : SecondCountableTopology (lift T.val) :=
    inferInstanceAs (SecondCountableTopology ↥(lift T.val : Set σ.Extension))
  have hpT (T : S) : Continuous (pT T) := (hp.comp continuous_subtype_val).subtype_mk _
  have hproperT (T : S) : IsProperMap (pT T) :=
    isProperMap_of_comp_of_inj (hpT T) continuous_subtype_val (hproper.restrict (hclosed T))
      Subtype.val_injective
  let _ (T : S) : (μT T).IsHaarMeasure := hμT T
  let _ (T : S) : (μBT T).IsHaarMeasure := Measure.isHaarMeasure_map (μT T) (pT T) (hpT T)
    (p.subgroupComap_surjective T.val.val hs) (isProperMap_iff_tendsto_cocompact.mp (hproperT T)).2
  let _ (T : S) : (μBT T).IsMulRightInvariant :=
    T.val.isMulRightInvariant_of_isHaarMeasure (μBT T)
  let _ (T : S) : (μT T).IsMulRightInvariant := isMulRightInvariant_of_haar_pushforward (pT T)
    (hpT T) (μT T)
  have hexists (T : S) : CompatibleMeasureExists (lift T.val) μ (μT T) := by
    let _ : (μT T).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (μT T)
    exact compatibleMeasureExists (lift T.val) (hclosed T) μ (μT T)
  choose νT hνT using hexists
  obtain ⟨-, μCB, νB, hCB, hWeyl⟩ :=
    BaseChange.weylIntegrationFormula F r μB S hS μBT (fun T => inferInstance)
  have hLiftMeasures (T : S) (t : lift T.val) :
      ∃ (η : Measure (twistedCentralizer (MonoidHom.id σ.Extension) t.val))
        (τ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id σ.Extension) t.val))),
        ∀ ht : isGoodRegular t.val,
          (∃ (_ : η.IsHaarMeasure) (_ : η.IsMulRightInvariant),
            η.map Subtype.val = (μT T).map Subtype.val ∧
            IsCompatible (twistedCentralizer (MonoidHom.id σ.Extension) t.val) μ η τ) ∧
          ∀ w : GeneralLinear r F → ℂ,
            (Integrable (twistedOrbitFunction (MonoidHom.id (GeneralLinear r F)) (pT T t).val w)
                (νB T ⟨pT T t, ht.1⟩) ↔
              Integrable (twistedOrbitFunction (MonoidHom.id σ.Extension) t.val (w ∘ p)) τ) ∧
            orbitalIntegral t.val τ (w ∘ p) =
              orbitalIntegral (pT T t).val (νB T ⟨pT T t, ht.1⟩) w := by
    by_cases ht : isGoodRegular t.val
    · let γ : T.val.regularPoints := ⟨pT T t, ht.1⟩
      have hKT : glCentralizer (p t.val) = T.val.val := T.val.glCentralizer_eq_of_regularPoint γ
      have hK : IsClosed (glCentralizer (p t.val) : Set (GeneralLinear r F)) := by
        rw [hKT]
        exact T.val.isClosed_val
      have hcomap : lift T.val = (glCentralizer (p t.val)).comap p := by
        rw [hKT]
      have hH' : lift T.val = twistedCentralizer (MonoidHom.id σ.Extension) t.val :=
        hcomap.trans (centralizer_eq_comap_of_good p ht.2).symm
      obtain ⟨hHaar, hRight, hmap, hcompat⟩ := hCB T γ
      have hmap' : (μCB T γ).map Subtype.val = (μT T).map (p ∘ Subtype.val) :=
        hmap.trans (Measure.map_map measurable_subtype_coe (hpT T).measurable)
      obtain ⟨η, τ, htransport⟩ := transportOrbitalMeasures p hp ho hs t.val (lift T.val) hH' hcomap
        hK μ (μT T) (νT T) (hνT T) (μCB T γ) (rightInvariant' := hRight) (haar' := hHaar)
        (νB T γ) hmap' hcompat
      exact ⟨η, τ, fun _ => htransport⟩
    · exact ⟨0, 0, fun h => (ht h).elim⟩
  choose μC ν hchoice using hLiftMeasures
  refine ⟨μC, ν, fun T t ht => (hchoice T t ht).1, ?_⟩
  intro χ f hχ hχinv hf hint
  let h (x : σ.Extension) := χ x * f x
  have hcentral (a : rootsOfUnity n F) (x : σ.Extension) : h (inl σ a * x) = h x := by
    have hcancel : (ε.val a : ℂ) * ((ε.val a)⁻¹ : ℂˣ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      h (inl σ a * x) = ((ε.val a : ℂ) * ((ε.val a)⁻¹ : ℂˣ)) * h x := by
        dsimp only [h]
        rw [hχ, hf]
        ring
      _ = h x := by rw [hcancel, one_mul]
  let hbar (b : GeneralLinear r F) := h (sectionMap σ b)
  have hcomp : hbar ∘ p = h := by
    funext x
    change h (sectionMap σ x.right) = h x
    exact (hcentral x.left (sectionMap σ x.right)).symm.trans (congrArg h (inl_mul_sectionMap σ x))
  let _ : PolishSpace σ.Extension := polishSpace_of_locallyCompact_group σ.Extension
  have hhbar : Integrable hbar μB := by
    apply integrable_of_comp_with_countable_kernel p hp.measurable hs
    rw [hcomp]
    exact hint
  obtain ⟨hinner, houter, hsum, hbase⟩ := hWeyl hbar hhbar
  have hpres (T : S) : MeasurePreserving (pT T) (μT T) (μBT T) := ⟨(hpT T).measurable, rfl⟩
  refine ⟨fun T => ?_, ?_⟩
  · filter_upwards [(hpres T).quasiMeasurePreserving.ae (hinner T)] with t ht hgood
    have hi := ((hchoice T t hgood).2 hbar).1.mp (ht hgood.1)
    simpa only [hcomp] using hi
  let baseIntegrand (T : S) (γ : T.val.val) : ℂ :=
    if hreg : γ ∈ T.val.regularPoints then
      (T.val.integrationWeight γ : ℂ) * orbitalIntegral γ.val (νB T ⟨γ, hreg⟩) hbar
    else 0
  let coverIntegrand (T : S) (t : lift T.val) : ℂ :=
    if isGoodRegular t.val then
      (T.val.integrationWeight (pT T t) : ℂ) * orbitalIntegral t.val (ν T t) h
    else 0
  change (∀ T : S, Integrable (coverIntegrand T) (μT T)) ∧
    Summable (fun T : S => ∫ t, ‖coverIntegrand T t‖ ∂μT T) ∧
    (∫ x, h x ∂μ) = ∑' T : S, ∫ t, coverIntegrand T t ∂μT T
  have heq (T : S) : coverIntegrand T = baseIntegrand T ∘ pT T := by
    funext t
    dsimp only [coverIntegrand, baseIntegrand, Function.comp_apply]
    by_cases hreg : pT T t ∈ T.val.regularPoints
    · rw [dite_eq_left hreg]
      by_cases hgood : IsGoodCoverElement p t.val
      · have ht : isGoodRegular t.val := ⟨hreg, hgood⟩
        rw [ite_eq_left ht]
        exact congrArg ((T.val.integrationWeight (pT T t) : ℂ) * ·)
          (by simpa only [hcomp] using ((hchoice T t ht).2 hbar).2)
      · have ht : ¬ isGoodRegular t.val := fun ht => hgood ht.2
        have hχzero : χ t.val = 0 := genuine_eq_zero_of_not_good σ ε χ hχ hχinv hgood
        have hzero : twistedOrbitFunction (MonoidHom.id (GeneralLinear r F)) (pT T t).val hbar = 0 := by
          funext q
          induction q using Quotient.inductionOn with
          | h b =>
            obtain ⟨x, rfl⟩ := hs b
            change hbar ((p x)⁻¹ * p t.val * p x) = 0
            rw [← map_inv p x, ← map_mul p, ← map_mul p]
            change (hbar ∘ p) (x⁻¹ * t.val * x) = 0
            rw [hcomp]
            change χ (x⁻¹ * t.val * x) * f (x⁻¹ * t.val * x) = 0
            rw [hχinv, hχzero, zero_mul]
        simp only [ite_eq_right ht, orbitalIntegral, twistedOrbitalIntegral, hzero, Pi.zero_apply,
          integral_zero, mul_zero]
    · have ht : ¬ isGoodRegular t.val := fun ht => hreg ht.1
      rw [ite_eq_right ht, dite_eq_right hreg]
  change ∀ T : S, Integrable (baseIntegrand T) (μBT T) at houter
  have hcover (T : S) : Integrable (coverIntegrand T) (μT T) := by
    rw [heq T]
    exact (hpres T).integrable_comp_of_integrable (houter T)
  have hnorm (T : S) : (∫ t, ‖coverIntegrand T t‖ ∂μT T) =
      (∫ γ, ‖baseIntegrand T γ‖ ∂μBT T) := by
    rw [heq T]
    exact (integral_map (hpT T).measurable.aemeasurable
      (houter T).norm.aestronglyMeasurable).symm
  have hintegral (T : S) : (∫ t, coverIntegrand T t ∂μT T) =
      (∫ γ, baseIntegrand T γ ∂μBT T) := by
    rw [heq T]
    exact (integral_map (hpT T).measurable.aemeasurable (houter T).aestronglyMeasurable).symm
  refine ⟨hcover, hsum.congr (fun T => (hnorm T).symm), ?_⟩
  calc
    ∫ x, h x ∂μ = ∫ b, hbar b ∂μB := by
      rw [← hcomp]
      exact (integral_map hp.measurable.aemeasurable hhbar.aestronglyMeasurable).symm
    _ = ∑' T : S, ∫ γ, baseIntegrand T γ ∂μBT T := hbase
    _ = ∑' T : S, ∫ t, coverIntegrand T t ∂μT T := tsum_congr fun T => (hintegral T).symm

end Langlands.KazhdanPatterson
