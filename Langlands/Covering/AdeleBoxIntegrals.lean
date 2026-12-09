import Langlands.Covering.AdeleCovolumeHaar
import Langlands.Global.AdelesSecondCountable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrals of periodic functions over a box of adelic fundamental domains

Let `F = adeleCovolumeDomain K` be the selected fundamental domain of `K` in `𝔸_K`, carrying the
covolume-one Haar measure. For a finite index type `ι`, the box `F^ι` with the product measure
represents the Haar probability measure of `(𝔸_K / K)^ι` (`measurePreserving_coordinateQuotient`).
For a continuous function on `𝔸_K^ι` that is periodic under `K^ι`, this module proves that the
box integral is unchanged

* by an adelic translation (`integral_box_add`);
* by a shear that adds to the coordinates in a subset of `ι` a continuous adelic function of the
  other coordinates, provided the function is periodic in the sheared coordinates
  (`integral_box_shear`);
* by a continuous additive automorphism of `𝔸_K^ι` that, with its inverse, maps `K^ι` into
  itself (`integral_box_comp_addEquiv`).

It also proves that continuous functions are integrable for the box measure and for products of
two boxes, that a probability measure on a compact Hausdorff additive group that is invariant
under left translation is the normalized Haar measure, and that integrals of jointly continuous
functions over a compact space depend continuously on a parameter
(`continuous_integral_of_compactSpace`).
-/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Set Topology Filter Langlands.Global NumberField
open scoped ENNReal

section Compact

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- A continuous function on a compact space is integrable for a finite measure. -/
theorem integrable_of_continuous_of_compactSpace (ν : Measure Y) [IsFiniteMeasure ν]
    {f : Y → ℂ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact

/-- The integral over a compact space, for a finite measure, of a jointly continuous function
depends continuously on the parameter. -/
theorem continuous_integral_of_compactSpace (ν : Measure Y) [IsFiniteMeasure ν]
    {Φ : X → Y → ℂ} (hΦ : Continuous (Function.uncurry Φ)) :
    Continuous fun x => ∫ y, Φ x y ∂ν := by
  have hcont (x : X) : Continuous (Φ x) := hΦ.comp (Continuous.prodMk_right x)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  set R : ℝ := ν.real univ with hR
  have hR0 : 0 ≤ R := measureReal_nonneg
  have hcpos : 0 < R + 1 := by linarith
  set δ := ε / (R + 1) with hδ
  have hδpos : 0 < δ := div_pos hε hcpos
  let n : Set (X × Y) := {q | ‖Φ q.1 q.2 - Φ x₀ q.2‖ < δ}
  have hn : IsOpen n :=
    isOpen_lt (hΦ.sub ((hcont x₀).comp continuous_snd)).norm continuous_const
  have hsub : ({x₀} : Set X) ×ˢ (univ : Set Y) ⊆ n := by
    rintro ⟨x, y⟩ ⟨hx, -⟩
    simp only [mem_singleton_iff] at hx
    subst hx
    simp [n, hδpos]
  obtain ⟨U, V, hU, -, hxU, hyV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hn hsub
  filter_upwards [hU.mem_nhds (hxU rfl)] with x hx
  rw [dist_eq_norm, ← integral_sub (integrable_of_continuous_of_compactSpace ν (hcont x))
    (integrable_of_continuous_of_compactSpace ν (hcont x₀))]
  have hbound : ∀ y, ‖Φ x y - Φ x₀ y‖ ≤ δ := fun y =>
    (show (x, y) ∈ n from hUV ⟨hx, hyV (mem_univ y)⟩).le
  calc ‖∫ y, (Φ x y - Φ x₀ y) ∂ν‖ ≤ δ * R :=
        norm_integral_le_of_norm_le_const (ae_of_all _ hbound)
    _ < ε := by
        rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ hcpos]
        nlinarith

end Compact

section HaarUniqueness

/-- On a compact Hausdorff group, an additively left invariant probability measure is the
normalized Haar measure. -/
theorem eq_of_isProbabilityMeasure_of_isAddLeftInvariant {Z : Type*} [AddGroup Z]
    [TopologicalSpace Z] [IsTopologicalAddGroup Z] [CompactSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] (ν η : Measure Z) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure η] [ν.IsAddLeftInvariant] [η.IsAddHaarMeasure] : ν = η := by
  have h : ν = (Measure.addHaarScalarFactor ν η : ℝ≥0∞) • η := by
    simpa only [ENNReal.smul_def] using Measure.isAddInvariant_eq_smul_of_compactSpace ν η
  have hc := congrArg (fun m : Measure Z => m univ) h
  simp only [measure_univ, Measure.smul_apply, smul_eq_mul, mul_one] at hc
  rw [← hc, one_smul] at h
  exact h

end HaarUniqueness

section Box

variable (K : Type u) [Field K] [NumberField K]

local instance : MeasurableSpace (Adeles K) := borel _
local instance : BorelSpace (Adeles K) := ⟨rfl⟩
local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
local instance : MeasurableSpace (AdeleQuotient K) := borel _
local instance : BorelSpace (AdeleQuotient K) := ⟨rfl⟩
local instance : SecondCountableTopology (AdeleQuotient K) := by
  have := adeles_secondCountableTopology K
  infer_instance
local instance : T2Space (AdeleQuotient K) := by
  have : IsClosed (principalAdeles K : Set (Adeles K)) := principalAdeles_isClosed K
  infer_instance

/-- The covolume-one Haar measure of `𝔸_K` restricted to the selected fundamental domain
`adeleCovolumeDomain K` of the principal adeles: a probability measure. -/
def adeleBoxMeasure : Measure (Adeles K) :=
  (adeleCovolumeHaar K).restrict (adeleCovolumeDomain K)

instance isProbabilityMeasure_adeleBoxMeasure : IsProbabilityMeasure (adeleBoxMeasure K) :=
  ⟨by
    rw [adeleBoxMeasure, Measure.restrict_apply_univ,
      measure_adeleCovolumeDomain K (isCovolumeOneAdeleHaar_adeleCovolumeHaar K)]⟩

variable {K}

/-- The rational vector `c ∈ K^ι` as an adelic vector. -/
abbrev rationalVector {ι : Type*} (c : ι → K) : ι → Adeles K := fun i => diagonal K (c i)

/-- Coordinatewise reduction `𝔸_K^ι → (𝔸_K / K)^ι`. -/
abbrev coordinateQuotient {ι : Type*} (t : ι → Adeles K) : ι → AdeleQuotient K :=
  fun i => adeleQuotientMap K (t i)

theorem isOpenQuotientMap_coordinateQuotient (ι : Type*) :
    IsOpenQuotientMap (coordinateQuotient (K := K) (ι := ι)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

theorem coordinateQuotient_add {ι : Type*} (t w : ι → Adeles K) :
    coordinateQuotient (t + w) = coordinateQuotient t + coordinateQuotient w := by
  funext i
  exact map_add (adeleQuotientMap K) (t i) (w i)

/-- A continuous function on `𝔸_K^ι` that is periodic under `K^ι` descends to a continuous
function on `(𝔸_K / K)^ι`. -/
theorem exists_continuous_descent {ι : Type*} {Z : Type*} [TopologicalSpace Z]
    {G : (ι → Adeles K) → Z} (hG : Continuous G)
    (hper : ∀ (c : ι → K) t, G (t + rationalVector c) = G t) :
    ∃ Gq : (ι → AdeleQuotient K) → Z, Continuous Gq ∧ ∀ t, Gq (coordinateQuotient t) = G t := by
  let lift : AdeleQuotient K → Adeles K :=
    Function.surjInv (QuotientAddGroup.mk_surjective (s := principalAdeles K))
  refine ⟨fun x => G fun i => lift (x i), ?_, ?_⟩
  · rw [← (isOpenQuotientMap_coordinateQuotient (K := K) ι).continuous_comp_iff]
    convert hG using 1
    funext t
    have hmem : ∀ i, -t i + lift (coordinateQuotient t i) ∈ principalAdeles K := fun i =>
      QuotientAddGroup.eq.mp
        (Function.surjInv_eq (QuotientAddGroup.mk_surjective (s := principalAdeles K)) _).symm
    choose c hc using hmem
    have hlift : (fun i => lift (coordinateQuotient t i)) = t + rationalVector c := by
      funext i
      change lift (coordinateQuotient t i) = t i + diagonal K (c i)
      rw [show diagonal K (c i) = -t i + lift (coordinateQuotient t i) from hc i]
      abel
    simp only [Function.comp_apply, hlift, hper]
  · intro t
    have hmem : ∀ i, -t i + lift (coordinateQuotient t i) ∈ principalAdeles K := fun i =>
      QuotientAddGroup.eq.mp
        (Function.surjInv_eq (QuotientAddGroup.mk_surjective (s := principalAdeles K)) _).symm
    choose c hc using hmem
    have hlift : (fun i => lift (coordinateQuotient t i)) = t + rationalVector c := by
      funext i
      change lift (coordinateQuotient t i) = t i + diagonal K (c i)
      rw [show diagonal K (c i) = -t i + lift (coordinateQuotient t i) from hc i]
      abel
    simp only [hlift, hper]

variable [CompactSpace (AdeleQuotient K)]

/-- A continuous periodic function on `𝔸_K^ι` is bounded. -/
theorem exists_bound_of_periodic {ι : Type*} [Finite ι] {G : (ι → Adeles K) → ℂ}
    (hG : Continuous G) (hper : ∀ (c : ι → K) t, G (t + rationalVector c) = G t) :
    ∃ C, ∀ t, ‖G t‖ ≤ C := by
  obtain ⟨Gq, hGq, hGqG⟩ := exists_continuous_descent hG hper
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hGq.continuousOn
  exact ⟨C, fun t => by rw [← hGqG]; exact hC _ (mem_univ _)⟩

/-- Coordinatewise reduction carries the box measure to the Haar probability measure of
`(𝔸_K / K)^ι`. -/
theorem measurePreserving_coordinateQuotient (ι : Type*) [Fintype ι] :
    MeasurePreserving (coordinateQuotient (K := K) (ι := ι))
      (Measure.pi fun _ : ι => adeleBoxMeasure K)
      (Measure.pi fun _ : ι => adeleQuotientHaar K) :=
  measurePreserving_pi _ _ fun _ =>
    measurePreserving_adeleQuotientMap K (isCovolumeOneAdeleHaar_adeleCovolumeHaar K)

/-- The box integral of a continuous periodic function is invariant under adelic
translation. -/
theorem integral_box_add {ι : Type*} [Fintype ι] {G : (ι → Adeles K) → ℂ} (hG : Continuous G)
    (hper : ∀ (c : ι → K) t, G (t + rationalVector c) = G t) (w : ι → Adeles K) :
    ∫ t, G (t + w) ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) =
      ∫ t, G t ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) := by
  obtain ⟨Gq, hGq, hGqG⟩ := exists_continuous_descent hG hper
  have hmp := measurePreserving_coordinateQuotient (K := K) ι
  have := adeleQuotientHaar_isAddHaarMeasure K
  have hmeas : AEMeasurable (coordinateQuotient (K := K) (ι := ι))
      (Measure.pi fun _ : ι => adeleBoxMeasure K) := hmp.measurable.aemeasurable
  calc ∫ t, G (t + w) ∂(Measure.pi fun _ : ι => adeleBoxMeasure K)
      = ∫ t, Gq (coordinateQuotient w + coordinateQuotient t)
          ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) := by
        congr 1
        funext t
        rw [← hGqG, coordinateQuotient_add, add_comm]
    _ = ∫ x, Gq (coordinateQuotient w + x) ∂(Measure.pi fun _ : ι => adeleQuotientHaar K) := by
        rw [← hmp.map_eq, integral_map hmeas]
        rw [hmp.map_eq]
        exact (hGq.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    _ = ∫ x, Gq x ∂(Measure.pi fun _ : ι => adeleQuotientHaar K) :=
        integral_add_left_eq_self Gq (coordinateQuotient w)
    _ = ∫ t, Gq (coordinateQuotient t) ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) := by
        rw [← hmp.map_eq, integral_map hmeas]
        rw [hmp.map_eq]
        exact hGq.aestronglyMeasurable
    _ = ∫ t, G t ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) := by
        simp only [hGqG]

omit [CompactSpace (AdeleQuotient K)] in
/-- The box measure is concentrated on the compact set `(closure F)^ι`, so continuous functions are
integrable for it. -/
theorem integrable_box_of_continuous {ι : Type*} [Fintype ι] {G : (ι → Adeles K) → ℂ}
    (hG : Continuous G) : Integrable G (Measure.pi fun _ : ι => adeleBoxMeasure K) := by
  have hS : IsCompact (Set.pi univ fun _ : ι => closure (adeleCovolumeDomain K)) :=
    isCompact_univ_pi fun _ => isCompact_closure_adeleCovolumeDomain K
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hG.continuousOn
  refine Integrable.of_bound hG.aestronglyMeasurable C ?_
  have hae : ∀ᵐ t ∂(Measure.pi fun _ : ι => adeleBoxMeasure K),
      t ∈ Set.pi univ fun _ : ι => closure (adeleCovolumeDomain K) := by
    rw [ae_iff]
    have hsub : {t : ι → Adeles K | ¬ t ∈ Set.pi univ fun _ : ι => closure (adeleCovolumeDomain K)}
        ⊆ ⋃ i, (fun t : ι → Adeles K => t i) ⁻¹' (closure (adeleCovolumeDomain K))ᶜ := by
      intro t ht
      have hn : ¬ ∀ i, t i ∈ closure (adeleCovolumeDomain K) := fun h => ht (fun i _ => h i)
      push Not at hn
      obtain ⟨i, hi⟩ := hn
      exact mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    refine Measure.pi_eval_preimage_null _ ?_
    rw [adeleBoxMeasure, Measure.restrict_apply' (measurableSet_adeleCovolumeDomain K)]
    exact measure_mono_null (fun x hx => absurd (subset_closure hx.2) hx.1) measure_empty
  filter_upwards [hae] with t ht using hC t ht

omit [CompactSpace (AdeleQuotient K)] in
/-- Continuous functions on a product of two boxes are integrable for the product measure. -/
theorem integrable_box_prod_of_continuous {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {G : (ι → Adeles K) × (ι' → Adeles K) → ℂ} (hG : Continuous G) :
    Integrable G ((Measure.pi fun _ : ι => adeleBoxMeasure K).prod
      (Measure.pi fun _ : ι' => adeleBoxMeasure K)) := by
  have he := measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι' => adeleBoxMeasure K)
  rw [← he.integrable_comp_emb (MeasurableEquiv.sumPiEquivProdPi _).measurableEmbedding]
  refine integrable_box_of_continuous (hG.comp ?_)
  change Continuous fun t : ι ⊕ ι' → Adeles K => ((fun i => t (.inl i)), fun i => t (.inr i))
  exact (continuous_pi fun i => continuous_apply _).prodMk (continuous_pi fun i => continuous_apply _)

/-- Shear invariance of box integrals: translating the coordinates in `P` by a continuous function
of the other coordinates does not change the box integral of a continuous function that is
periodic in the coordinates in `P`. -/
theorem integral_box_shear {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    {G : (ι → Adeles K) → ℂ} (hG : Continuous G)
    (hper : ∀ c : ι → K, (∀ i, ¬ P i → c i = 0) → ∀ t, G (t + rationalVector c) = G t)
    {W : (ι → Adeles K) → ι → Adeles K} (hW : Continuous W)
    (hWP : ∀ t i, ¬ P i → W t i = 0)
    (hWdep : ∀ t t', (∀ i, ¬ P i → t i = t' i) → W t = W t') :
    ∫ t, G (t + W t) ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) =
      ∫ t, G t ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Adeles K) P
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => adeleBoxMeasure K) P
  let H : ((i : Subtype P) → Adeles K) × ((i : {i // ¬ P i}) → Adeles K) → ℂ :=
    fun z => G (e.symm z)
  let V : ((i : {i // ¬ P i}) → Adeles K) → (i : Subtype P) → Adeles K :=
    fun y i => W (e.symm (0, y)) i
  have hesymm : Continuous e.symm := by
    refine continuous_pi fun i => ?_
    change Continuous fun z : ((i : Subtype P) → Adeles K) × ((i : {i // ¬ P i}) → Adeles K) =>
      if h : P i then z.1 ⟨i, h⟩ else z.2 ⟨i, h⟩
    split_ifs with h
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd
  have hH : Continuous H := hG.comp hesymm
  have hV : Continuous V := continuous_pi fun i => (continuous_apply (i : ι)).comp
    (hW.comp (hesymm.comp (Continuous.prodMk continuous_const continuous_id)))
  have key : ∀ t, G (t + W t) = H ((e t).1 + V (e t).2, (e t).2) := by
    intro t
    have hWt : W t = W (e.symm (0, (e t).2)) := hWdep _ _ fun i hi => by
      change t i = (if h : P i then (0 : (i : Subtype P) → Adeles K) ⟨i, h⟩ else t i)
      simp [hi]
    change G (t + W t) = G (e.symm _)
    congr 1
    funext i
    change t i + W t i = (if h : P i then ((e t).1 + V (e t).2) ⟨i, h⟩ else (e t).2 ⟨i, h⟩)
    split_ifs with h
    · change t i + W t i = t i + W (e.symm (0, (e t).2)) i
      rw [← hWt]
    · change t i + W t i = t i
      rw [hWP t i h, add_zero]
  have hint1 : Integrable (fun z => H (z.1 + V z.2, z.2))
      ((Measure.pi fun _ : Subtype P => adeleBoxMeasure K).prod
        (Measure.pi fun _ : {i // ¬ P i} => adeleBoxMeasure K)) := by
    rw [← he.integrable_comp_emb e.measurableEmbedding]
    have : (fun z => H (z.1 + V z.2, z.2)) ∘ e = fun t => G (t + W t) :=
      funext fun t => (key t).symm
    rw [this]
    exact integrable_box_of_continuous (hG.comp (continuous_id.add hW))
  have hint2 : Integrable H
      ((Measure.pi fun _ : Subtype P => adeleBoxMeasure K).prod
        (Measure.pi fun _ : {i // ¬ P i} => adeleBoxMeasure K)) := by
    rw [← he.integrable_comp_emb e.measurableEmbedding]
    have : H ∘ e = G := funext fun t => congrArg G (e.symm_apply_apply t)
    rw [this]
    exact integrable_box_of_continuous hG
  have hinner : ∀ y, ∫ x, H (x + V y, y) ∂(Measure.pi fun _ : Subtype P => adeleBoxMeasure K) =
      ∫ x, H (x, y) ∂(Measure.pi fun _ : Subtype P => adeleBoxMeasure K) := by
    intro y
    refine integral_box_add (G := fun x => H (x, y))
      (hH.comp (continuous_id.prodMk continuous_const)) ?_ (V y)
    intro c x
    change G (e.symm (x + rationalVector c, y)) = G (e.symm (x, y))
    let c' : ι → K := fun i => if h : P i then c ⟨i, h⟩ else 0
    rw [← hper c' (fun i hi => by simp [c', hi]) (e.symm (x, y))]
    congr 1
    funext i
    change (if h : P i then (x + rationalVector c) ⟨i, h⟩ else y ⟨i, h⟩) =
      (if h : P i then x ⟨i, h⟩ else y ⟨i, h⟩) + diagonal K (c' i)
    by_cases h : P i
    · simp [h, c']
    · simp [h, c']
  calc ∫ t, G (t + W t) ∂(Measure.pi fun _ : ι => adeleBoxMeasure K)
      = ∫ t, (fun z => H (z.1 + V z.2, z.2)) (e t)
          ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) := by
        congr 1
        funext t
        exact key t
    _ = ∫ z, H (z.1 + V z.2, z.2) ∂((Measure.pi fun _ : Subtype P => adeleBoxMeasure K).prod
          (Measure.pi fun _ : {i // ¬ P i} => adeleBoxMeasure K)) :=
        he.integral_comp' (fun z => H (z.1 + V z.2, z.2))
    _ = ∫ y, ∫ x, H (x + V y, y) ∂(Measure.pi fun _ : Subtype P => adeleBoxMeasure K)
          ∂(Measure.pi fun _ : {i // ¬ P i} => adeleBoxMeasure K) := integral_prod_symm _ hint1
    _ = ∫ y, ∫ x, H (x, y) ∂(Measure.pi fun _ : Subtype P => adeleBoxMeasure K)
          ∂(Measure.pi fun _ : {i // ¬ P i} => adeleBoxMeasure K) := by
        congr 1
        funext y
        exact hinner y
    _ = ∫ z, H z ∂((Measure.pi fun _ : Subtype P => adeleBoxMeasure K).prod
          (Measure.pi fun _ : {i // ¬ P i} => adeleBoxMeasure K)) :=
        (integral_prod_symm _ hint2).symm
    _ = ∫ t, H (e t) ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) := (he.integral_comp' H).symm
    _ = ∫ t, G t ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) := by
        congr 1
        funext t
        exact congrArg G (e.symm_apply_apply t)

omit [CompactSpace (AdeleQuotient K)] in
theorem coordinateQuotient_rationalVector {ι : Type*} (c : ι → K) :
    coordinateQuotient (rationalVector c) = 0 := by
  funext i
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨c i, rfl⟩

omit [CompactSpace (AdeleQuotient K)] in
/-- A continuous additive map of `𝔸_K^ι` that preserves `K^ι` descends to a continuous additive
map of `(𝔸_K / K)^ι`. -/
theorem exists_continuous_descent_addMonoidHom {ι : Type*} (L : (ι → Adeles K) →+ (ι → Adeles K))
    (hL : Continuous L) (hrat : ∀ c : ι → K, ∃ c' : ι → K, L (rationalVector c) = rationalVector c') :
    ∃ T : (ι → AdeleQuotient K) →+ (ι → AdeleQuotient K), Continuous T ∧
      ∀ t, T (coordinateQuotient t) = coordinateQuotient (L t) := by
  have hq : Continuous (coordinateQuotient (K := K) (ι := ι)) :=
    (isOpenQuotientMap_coordinateQuotient (K := K) ι).continuous
  obtain ⟨T, hT, hTL⟩ := exists_continuous_descent (Z := ι → AdeleQuotient K) (hq.comp hL)
    (fun c t => by
      obtain ⟨c', hc'⟩ := hrat c
      simp only [Function.comp_apply, map_add, hc', coordinateQuotient_add,
        coordinateQuotient_rationalVector, add_zero])
  replace hTL : ∀ t, T (coordinateQuotient t) = coordinateQuotient (L t) := hTL
  have hsurj := (isOpenQuotientMap_coordinateQuotient (K := K) ι).surjective
  refine ⟨{ toFun := T, map_zero' := ?_, map_add' := ?_ }, hT, hTL⟩
  · have hz : coordinateQuotient (0 : ι → Adeles K) = 0 := funext fun _ => map_zero _
    have h0 := hTL 0
    rw [map_zero, hz] at h0
    exact h0
  · intro x y
    obtain ⟨t, rfl⟩ := hsurj x
    obtain ⟨w, rfl⟩ := hsurj y
    rw [← coordinateQuotient_add, hTL, hTL, hTL, map_add, coordinateQuotient_add]

/-- The box integral of a continuous periodic function is invariant under a continuous additive
automorphism of `𝔸_K^ι` that preserves `K^ι`, with continuous inverse preserving `K^ι`. -/
theorem integral_box_comp_addEquiv {ι : Type*} [Fintype ι] (L : (ι → Adeles K) ≃+ (ι → Adeles K))
    (hL : Continuous L) (hL' : Continuous L.symm)
    (hLrat : ∀ c : ι → K, ∃ c' : ι → K, L (rationalVector c) = rationalVector c')
    (hL'rat : ∀ c : ι → K, ∃ c' : ι → K, L.symm (rationalVector c) = rationalVector c')
    {G : (ι → Adeles K) → ℂ} (hG : Continuous G)
    (hper : ∀ (c : ι → K) t, G (t + rationalVector c) = G t) :
    ∫ t, G (L t) ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) =
      ∫ t, G t ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) := by
  obtain ⟨Gq, hGq, hGqG⟩ := exists_continuous_descent hG hper
  obtain ⟨T, hT, hTL⟩ := exists_continuous_descent_addMonoidHom L.toAddMonoidHom hL hLrat
  obtain ⟨T', -, hT'L⟩ := exists_continuous_descent_addMonoidHom L.symm.toAddMonoidHom hL' hL'rat
  have hsurjq := (isOpenQuotientMap_coordinateQuotient (K := K) ι).surjective
  have hTsurj : Function.Surjective T := fun x => by
    obtain ⟨t, rfl⟩ := hsurjq x
    exact ⟨T' (coordinateQuotient t), by
      rw [hT'L, hTL]
      simp⟩
  have hmp := measurePreserving_coordinateQuotient (K := K) ι
  have := adeleQuotientHaar_isAddHaarMeasure K
  set η := Measure.pi fun _ : ι => adeleQuotientHaar K
  have hηmap : Measure.map T η = η := by
    have : (Measure.map T η).IsAddLeftInvariant :=
      isAddLeftInvariant_map T.toAddHom hT.measurable hTsurj
    exact eq_of_isProbabilityMeasure_of_isAddLeftInvariant _ _
  have hmeas : AEMeasurable (coordinateQuotient (K := K) (ι := ι))
      (Measure.pi fun _ : ι => adeleBoxMeasure K) := hmp.measurable.aemeasurable
  calc ∫ t, G (L t) ∂(Measure.pi fun _ : ι => adeleBoxMeasure K)
      = ∫ t, (Gq ∘ T) (coordinateQuotient t) ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) := by
        congr 1
        funext t
        simp only [Function.comp_apply]
        rw [hTL, hGqG]
        rfl
    _ = ∫ x, (Gq ∘ T) x ∂η := by
        rw [← hmp.map_eq, integral_map hmeas]
        rw [hmp.map_eq]
        exact (hGq.comp hT).aestronglyMeasurable
    _ = ∫ x, Gq x ∂η := by
        change ∫ x, Gq (T x) ∂η = _
        rw [← integral_map hT.measurable.aemeasurable hGq.aestronglyMeasurable, hηmap]
    _ = ∫ t, Gq (coordinateQuotient t) ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) := by
        rw [← hmp.map_eq, integral_map hmeas]
        rw [hmp.map_eq]
        exact hGq.aestronglyMeasurable
    _ = ∫ t, G t ∂(Measure.pi fun _ : ι => adeleBoxMeasure K) := by
        simp only [hGqG]

end Box

end Langlands.Covering.GenuineAutomorphic
