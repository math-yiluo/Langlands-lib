import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelRealAction

/-! # Level slices of the Harris quotient

For the rational subgroup `Λ` of `G₁ × G(𝔸_f)`, an open subgroup `J` of `G(𝔸_f)` and
`x ∈ G(𝔸_f)`, the image of `G₁ × x J` in `Λ \ (G₁ × G(𝔸_f))` is a clopen set, the level slice.
It maps onto `Δ_x \ G'`, where `G'` is a copy of `G₁` under `η` and `Δ_x` is the image under `η`
of the real parts of the rational elements with finite part in `x J x⁻¹`. The push-forward of
the quotient measure restricted to the slice is a finite, right-invariant measure on
`Δ_x \ G'`, and `φ ↦ 1_slice · (φ ∘ pr)` is an isometric embedding of `L²(Δ_x \ G')` into
`L²(Λ \ (G₁ × G(𝔸_f)))` that intertwines right translation by `η a` with right translation
by `(a, 1)`. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

open MeasureTheory Set
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Pointwise

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

/-! ## Extension by zero -/

section ExtendByZero

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) {s : Set X} (hs : MeasurableSet s)

/-- Extension by zero from `L²(μ|_s)` to `L²(μ)`, a linear isometry. -/
def extendByZero : Lp ℂ 2 (μ.restrict s) →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun f := MemLp.toLp (s.indicator f)
    ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f))
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    have h := (ae_restrict_iff' hs).mp (Lp.coeFn_add f g)
    filter_upwards [h] with y hy
    by_cases hys : y ∈ s
    · simp only [Pi.add_apply, indicator_of_mem hys, hy hys]
    · simp only [Pi.add_apply, indicator_of_notMem hys, add_zero]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    have h := (ae_restrict_iff' hs).mp (Lp.coeFn_smul c f)
    filter_upwards [h] with y hy
    by_cases hys : y ∈ s
    · simp only [Pi.smul_apply, indicator_of_mem hys, hy hys]
    · simp only [Pi.smul_apply, indicator_of_notMem hys, smul_zero]
  norm_map' f := by
    change ‖MemLp.toLp (s.indicator f)
      ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f))‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]

theorem extendByZero_coeFn (f : Lp ℂ 2 (μ.restrict s)) :
    (extendByZero μ hs f : X → ℂ) =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f))

end ExtendByZero

/-! ## Continuity on the image of an open set under an open map -/

theorem continuousOn_image_of_isOpenMap {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {p : X → Y} (hp : IsOpenMap p) {O : Set X}
    (hO : IsOpen O) {f : Y → Z} (hf : ContinuousOn (f ∘ p) O) : ContinuousOn f (p '' O) := by
  rw [continuousOn_open_iff (hp O hO)]
  intro t ht
  have he : p '' O ∩ f ⁻¹' t = p '' (O ∩ (f ∘ p) ⁻¹' t) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨z, ⟨hz, hy⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hy⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, hy⟩
  rw [he]
  exact hp _ (hf.isOpen_inter_preimage hO ht)

/-! ## The slice subgroup, the slice region and the slice projection -/

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "G₁" => (normOne σ)
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ
local notation "H" => QuotientPoints σ
local notation "Λ" => rationalSubgroup σ
local notation "Q" => LeftQuotient (rationalSubgroup σ)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (η : normOne σ ≃ₜ* G') (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints σ))
  (x : AlgebraInvolution.FiniteAdelicPoints σ)

/-- The real parts, transported by `η`, of the rational elements whose finite part lies in
`x J x⁻¹`. -/
def levelSliceSubgroup : Subgroup G' where
  carrier := {u | ∃ γ ∈ Λ, γ.1 = η.symm u ∧ x⁻¹ * γ.2 * x ∈ J}
  one_mem' := ⟨1, (rationalSubgroup σ).one_mem, (map_one η.symm).symm, by
    change x⁻¹ * 1 * x ∈ J
    rw [mul_one, inv_mul_cancel]
    exact J.one_mem⟩
  mul_mem' := by
    rintro u v ⟨γ, hγ, h1, h2⟩ ⟨δ, hδ, h1', h2'⟩
    refine ⟨γ * δ, (rationalSubgroup σ).mul_mem hγ hδ, ?_, ?_⟩
    · change γ.1 * δ.1 = _
      rw [h1, h1', map_mul]
    · change x⁻¹ * (γ.2 * δ.2) * x ∈ J
      have he : x⁻¹ * (γ.2 * δ.2) * x = (x⁻¹ * γ.2 * x) * (x⁻¹ * δ.2 * x) := by group
      rw [he]
      exact J.mul_mem h2 h2'
  inv_mem' := by
    rintro u ⟨γ, hγ, h1, h2⟩
    refine ⟨γ⁻¹, (rationalSubgroup σ).inv_mem hγ, ?_, ?_⟩
    · change γ.1⁻¹ = _
      rw [h1, map_inv]
    · change x⁻¹ * γ.2⁻¹ * x ∈ J
      have he : x⁻¹ * γ.2⁻¹ * x = (x⁻¹ * γ.2 * x)⁻¹ := by group
      rw [he]
      exact J.inv_mem h2

local notation "Δ" => levelSliceSubgroup σ η J x

/-- The slice subgroup is discrete when `Λ` is discrete and `J` is compact: a compact
neighbourhood `C` of `1` in `G₁` meets the real parts of only finitely many rational elements
with finite part in `x J x⁻¹`. -/
theorem discreteTopology_levelSliceSubgroup [T2Space (QuotientPoints σ)] [T2Space G']
    [WeaklyLocallyCompactSpace (normOne σ)] [DiscreteTopology (rationalSubgroup σ)]
    (hJ : IsCompact (J : Set (AlgebraInvolution.FiniteAdelicPoints σ))) :
    DiscreteTopology (levelSliceSubgroup σ η J x) := by
  obtain ⟨C, hC, hC1⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds (1 : normOne σ)
  let S : Set Gf := (fun g => x * g * x⁻¹) '' (J : Set Gf)
  have hS : IsCompact S := hJ.image (by fun_prop)
  let K : Set H := C ×ˢ S
  have hK : IsCompact K := hC.prod hS
  have hΛ : IsClosed (Λ : Set H) := Subgroup.isClosed_of_discreteTopology
  let F : Set Λ := Subtype.val ⁻¹' K
  have hF : F.Finite :=
    (hΛ.isClosedEmbedding_subtypeVal.isCompact_preimage hK).finite_of_discrete
  let T : Set G' := (fun γ : Λ => η γ.1.1) '' F
  have hT : T.Finite := hF.image _
  let O : Set G' := η.symm ⁻¹' interior C \ (T \ {1})
  have hO : IsOpen O :=
    (isOpen_interior.preimage η.symm.continuous).sdiff (hT.subset sdiff_subset).isClosed
  refine discreteTopology_of_isOpen_singleton_one (isOpen_induced_iff.mpr ⟨O, hO, ?_⟩)
  ext ⟨u, hu⟩
  change u ∈ O ↔ (⟨u, hu⟩ : levelSliceSubgroup σ η J x) = 1
  constructor
  · rintro ⟨hN, hT'⟩
    obtain ⟨γ, hγ, h1, h2⟩ := hu
    have hmem : u ∈ T := by
      refine ⟨⟨γ, hγ⟩, ⟨?_, ?_⟩, ?_⟩
      · change γ.1 ∈ C
        rw [h1]
        exact interior_subset hN
      · exact ⟨x⁻¹ * γ.2 * x, h2, by group⟩
      · change η γ.1 = u
        rw [h1, ContinuousMulEquiv.apply_symm_apply]
    have hu1 : u = 1 := by
      by_contra hne
      exact hT' ⟨hmem, hne⟩
    exact Subtype.ext hu1
  · intro he
    have hu1 : u = 1 := congrArg Subtype.val he
    subst hu1
    refine ⟨?_, fun h => h.2 rfl⟩
    change η.symm 1 ∈ interior C
    rw [map_one]
    exact mem_interior_iff_mem_nhds.mpr hC1

/-- The points of `G₁ × G(𝔸_f)` whose finite part lies in `x J`. -/
def levelSliceSource : Set H := {h | x⁻¹ * h.2 ∈ J}

/-- The level slice: the image of `G₁ × x J` in the quotient. -/
def levelSlice : Set Q := leftQuotientMap Λ '' levelSliceSource σ J x


theorem isOpen_levelSliceSource : IsOpen (levelSliceSource σ J x) := by
  have hc : Continuous (fun h : H => x⁻¹ * h.2) :=
    continuous_const.mul (continuous_snd : Continuous (Prod.snd : G₁ × Gf → Gf))
  exact J.isOpen.preimage hc

theorem isOpen_levelSlice : IsOpen (levelSlice σ J x) :=
  (leftQuotient_isOpenQuotientMap Λ).isOpenMap _ (isOpen_levelSliceSource σ J x)

theorem mk_mem_levelSlice_iff (h : H) :
    leftQuotientMap Λ h ∈ levelSlice σ J x ↔ ∃ γ ∈ Λ, x⁻¹ * (γ.2 * h.2) ∈ J := by
  constructor
  · rintro ⟨h', hh', he⟩
    have hr : h * h'⁻¹ ∈ Λ := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
    refine ⟨(h * h'⁻¹)⁻¹, (rationalSubgroup σ).inv_mem hr, ?_⟩
    change x⁻¹ * ((h.2 * h'.2⁻¹)⁻¹ * h.2) ∈ J
    have he' : (h.2 * h'.2⁻¹)⁻¹ * h.2 = h'.2 := by group
    rw [he']
    exact hh'
  · rintro ⟨γ, hγ, hJ⟩
    refine ⟨γ * h, hJ, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    have he : h * (γ * h)⁻¹ = γ⁻¹ := by group
    rw [he]
    exact (rationalSubgroup σ).inv_mem hγ

theorem isClosed_levelSlice : IsClosed (levelSlice σ J x) := by
  rw [← isOpen_compl_iff, ← (leftQuotient_isOpenQuotientMap Λ).isQuotientMap.isOpen_preimage]
  rw [isOpen_iff_forall_mem_open]
  intro h hh
  refine ⟨{h' | h.2⁻¹ * h'.2 ∈ J}, ?_, ?_, ?_⟩
  · intro h' hh' hU
    apply hh
    obtain ⟨γ, hγ, hJ⟩ := (mk_mem_levelSlice_iff σ J x h').mp hU
    refine (mk_mem_levelSlice_iff σ J x h).mpr ⟨γ, hγ, ?_⟩
    have he : x⁻¹ * (γ.2 * h.2) = (x⁻¹ * (γ.2 * h'.2)) * (h.2⁻¹ * h'.2)⁻¹ := by group
    rw [he]
    exact J.mul_mem hJ (J.inv_mem hh')
  · have hc : Continuous (fun h' : H => h.2⁻¹ * h'.2) :=
      continuous_const.mul (continuous_snd : Continuous (Prod.snd : G₁ × Gf → Gf))
    exact J.isOpen.preimage hc
  · change h.2⁻¹ * h.2 ∈ J
    rw [inv_mul_cancel]
    exact J.one_mem

theorem rightTranslate_real_mem_levelSlice_iff (a : G₁) (q : Q) :
    rightTranslate Λ ((a, 1) : H) q ∈ levelSlice σ J x ↔ q ∈ levelSlice σ J x := by
  induction q using Quotient.inductionOn with
  | h h =>
    let g : H := (a, 1)
    change leftQuotientMap Λ (h * g) ∈ _ ↔ leftQuotientMap Λ h ∈ _
    rw [mk_mem_levelSlice_iff, mk_mem_levelSlice_iff]
    have h2 : (h * g).2 = h.2 := by
      change h.2 * 1 = h.2
      rw [mul_one]
    rw [h2]

open Classical in
/-- The slice projection `⟦(a, x j)⟧ ↦ Δ η(a)` on the level slice, and the base point
elsewhere. -/
def levelSliceProj (q : Q) : LeftQuotient Δ :=
  if hq : q ∈ levelSlice σ J x then Quotient.mk _ (η hq.choose.1) else Quotient.mk _ 1

theorem levelSliceProj_mk (h : H) (hh : h ∈ levelSliceSource σ J x) :
    levelSliceProj σ η J x (leftQuotientMap Λ h) = Quotient.mk _ (η h.1) := by
  have hq : leftQuotientMap Λ h ∈ levelSlice σ J x := ⟨h, hh, rfl⟩
  simp only [levelSliceProj, hq, ↓reduceDIte]
  obtain ⟨hh', he⟩ := hq.choose_spec
  set h' := hq.choose
  have hr : h * h'⁻¹ ∈ Λ := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ⟨h * h'⁻¹, hr, ?_, ?_⟩)
  · change h.1 * h'.1⁻¹ = _
    rw [map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply,
      ContinuousMulEquiv.symm_apply_apply]
  · change x⁻¹ * (h.2 * h'.2⁻¹) * x ∈ J
    have he' : x⁻¹ * (h.2 * h'.2⁻¹) * x = (x⁻¹ * h.2) * (x⁻¹ * h'.2)⁻¹ * 1 := by group
    rw [he', mul_one]
    exact J.mul_mem hh (J.inv_mem hh')

theorem levelSliceProj_of_notMem {q : Q} (hq : q ∉ levelSlice σ J x) :
    levelSliceProj σ η J x q = Quotient.mk _ 1 := by
  simp only [levelSliceProj, hq, ↓reduceDIte]

theorem continuousOn_levelSliceProj :
    ContinuousOn (levelSliceProj σ η J x) (levelSlice σ J x) := by
  refine continuousOn_image_of_isOpenMap (leftQuotient_isOpenQuotientMap Λ).isOpenMap
    (isOpen_levelSliceSource σ J x) ?_
  have hc : Continuous (fun h : H => (Quotient.mk _ (η h.1) : LeftQuotient Δ)) :=
    continuous_quotient_mk'.comp
      (η.continuous.comp (continuous_fst : Continuous (Prod.fst : G₁ × Gf → G₁)))
  refine hc.continuousOn.congr ?_
  intro h hh
  exact levelSliceProj_mk σ η J x h hh

theorem measurable_levelSliceProj : Measurable (levelSliceProj σ η J x) := by
  classical
  have he : levelSliceProj σ η J x =
      (levelSlice σ J x).piecewise (levelSliceProj σ η J x) (fun _ => Quotient.mk _ 1) := by
    funext q
    by_cases hq : q ∈ levelSlice σ J x
    · rw [piecewise_eq_of_mem _ _ _ hq]
    · rw [piecewise_eq_of_notMem _ _ _ hq, levelSliceProj_of_notMem σ η J x hq]
  rw [he]
  exact (continuousOn_levelSliceProj σ η J x).measurable_piecewise continuousOn_const
    (isOpen_levelSlice σ J x).measurableSet

theorem levelSliceProj_rightTranslate (a : G₁) {q : Q} (hq : q ∈ levelSlice σ J x) :
    levelSliceProj σ η J x (rightTranslate Λ ((a, 1) : H) q) =
      rightTranslate Δ (η a) (levelSliceProj σ η J x q) := by
  obtain ⟨h, hh, rfl⟩ := hq
  let g : H := (a, 1)
  have hh' : h * g ∈ levelSliceSource σ J x := by
    change x⁻¹ * (h.2 * 1) ∈ J
    rw [mul_one]
    exact hh
  change levelSliceProj σ η J x (leftQuotientMap Λ (h * g)) = _
  rw [levelSliceProj_mk σ η J x _ hh', levelSliceProj_mk σ η J x _ hh, rightTranslate_mk]
  change Quotient.mk _ (η (h.1 * a)) = _
  rw [map_mul]

theorem mk_symm_mem_levelSliceSource (u : G') :
    (((η.symm u, x) : H)) ∈ levelSliceSource σ J x := by
  change x⁻¹ * x ∈ J
  rw [inv_mul_cancel]
  exact J.one_mem

theorem levelSliceProj_mk_symm (u : G') :
    levelSliceProj σ η J x (leftQuotientMap Λ ((η.symm u, x) : H)) = Quotient.mk _ u := by
  rw [levelSliceProj_mk σ η J x _ (mk_symm_mem_levelSliceSource σ η J x u)]
  change Quotient.mk _ (η (η.symm u)) = _
  rw [ContinuousMulEquiv.apply_symm_apply]

theorem levelSliceProj_image : levelSliceProj σ η J x '' levelSlice σ J x = univ := by
  refine eq_univ_of_forall fun c => ?_
  induction c using Quotient.inductionOn with
  | h u =>
    exact ⟨_, ⟨_, mk_symm_mem_levelSliceSource σ η J x u, rfl⟩,
      levelSliceProj_mk_symm σ η J x u⟩

/-- The slice quotient is compact. -/
theorem compactSpace_levelSliceQuotient [CompactSpace Q] : CompactSpace (LeftQuotient Δ) := by
  refine ⟨?_⟩
  rw [← levelSliceProj_image σ η J x]
  exact (isClosed_levelSlice σ J x).isCompact.image_of_continuousOn
    (continuousOn_levelSliceProj σ η J x)

/-! ## The slice measure and the slice embedding -/

section SliceMeasure

variable (ν : Measure (LeftQuotient (rationalSubgroup σ)))

/-- The slice measure: the push-forward of `ν` restricted to the level slice. -/
def levelSliceMeasure : Measure (LeftQuotient (levelSliceSubgroup σ η J x)) :=
  (ν.restrict (levelSlice σ J x)).map (levelSliceProj σ η J x)

theorem measurePreserving_levelSliceProj :
    MeasurePreserving (levelSliceProj σ η J x) (ν.restrict (levelSlice σ J x))
      (levelSliceMeasure σ η J x ν) :=
  ⟨measurable_levelSliceProj σ η J x, rfl⟩

instance [IsFiniteMeasure ν] : IsFiniteMeasure (levelSliceMeasure σ η J x ν) := by
  unfold levelSliceMeasure
  infer_instance

/-- The slice measure charges every nonempty open set. -/
theorem isOpenPosMeasure_levelSliceMeasure [ν.IsOpenPosMeasure] :
    (levelSliceMeasure σ η J x ν).IsOpenPosMeasure := by
  refine ⟨fun W hW hne => ?_⟩
  rw [levelSliceMeasure, Measure.map_apply (measurable_levelSliceProj σ η J x) hW.measurableSet,
    Measure.restrict_apply (hW.measurableSet.preimage (measurable_levelSliceProj σ η J x))]
  have hO : IsOpen (levelSliceProj σ η J x ⁻¹' W ∩ levelSlice σ J x) := by
    rw [inter_comm]
    exact (continuousOn_levelSliceProj σ η J x).isOpen_inter_preimage
      (isOpen_levelSlice σ J x) hW
  refine hO.measure_ne_zero ν ?_
  obtain ⟨c, hc⟩ := hne
  have hc' : c ∈ levelSliceProj σ η J x '' levelSlice σ J x := by
    rw [levelSliceProj_image]
    trivial
  obtain ⟨q, hq, rfl⟩ := hc'
  exact ⟨q, hc, hq⟩

variable (hν : ∀ g : QuotientPoints σ, MeasurePreserving (rightTranslate (rationalSubgroup σ) g) ν ν)

include hν in
/-- The slice measure is invariant under right translation by `G'`. -/
theorem levelSliceMeasure_rightInvariant (u : G') :
    MeasurePreserving (rightTranslate (levelSliceSubgroup σ η J x) u)
      (levelSliceMeasure σ η J x ν) (levelSliceMeasure σ η J x ν) := by
  let g : H := (η.symm u, 1)
  have hpre : rightTranslate Λ g ⁻¹' levelSlice σ J x = levelSlice σ J x := by
    ext q
    exact rightTranslate_real_mem_levelSlice_iff σ J x (η.symm u) q
  have hres : MeasurePreserving (rightTranslate Λ g) (ν.restrict (levelSlice σ J x))
      (ν.restrict (levelSlice σ J x)) := by
    have h := (hν g).restrict_preimage (isOpen_levelSlice σ J x).measurableSet
    rwa [hpre] at h
  refine ⟨(rightTranslate _ u).continuous.measurable, ?_⟩
  rw [levelSliceMeasure, Measure.map_map (rightTranslate _ u).continuous.measurable
    (measurable_levelSliceProj σ η J x)]
  have hcongr : (rightTranslate (levelSliceSubgroup σ η J x) u) ∘ levelSliceProj σ η J x
      =ᵐ[ν.restrict (levelSlice σ J x)] levelSliceProj σ η J x ∘ rightTranslate Λ g := by
    filter_upwards [ae_restrict_mem (isOpen_levelSlice σ J x).measurableSet] with q hq
    have h := levelSliceProj_rightTranslate σ η J x (η.symm u) hq
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    exact h.symm
  rw [Measure.map_congr hcongr, ← Measure.map_map (measurable_levelSliceProj σ η J x)
    (rightTranslate Λ g).continuous.measurable, hres.map_eq]

/-- The isometric embedding `φ ↦ 1_U · (φ ∘ pr)` of `L²` of the slice quotient into `L²(ν)`. -/
def levelSliceEmbedding : Lp ℂ 2 (levelSliceMeasure σ η J x ν) →ₗᵢ[ℂ] Lp ℂ 2 ν :=
  (extendByZero ν (isOpen_levelSlice σ J x).measurableSet).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (levelSliceProj σ η J x)
      (measurePreserving_levelSliceProj σ η J x ν))

theorem levelSliceEmbedding_coeFn (φ : Lp ℂ 2 (levelSliceMeasure σ η J x ν)) :
    (levelSliceEmbedding σ η J x ν φ : LeftQuotient (rationalSubgroup σ) → ℂ) =ᵐ[ν]
      (levelSlice σ J x).indicator (φ ∘ levelSliceProj σ η J x) := by
  have hU := (isOpen_levelSlice σ J x).measurableSet
  refine (extendByZero_coeFn ν hU (Lp.compMeasurePreservingₗᵢ ℂ (levelSliceProj σ η J x)
      (measurePreserving_levelSliceProj σ η J x ν) φ)).trans ?_
  have h := Lp.coeFn_compMeasurePreserving φ (measurePreserving_levelSliceProj σ η J x ν)
  have h' := (ae_restrict_iff' hU).mp h
  filter_upwards [h'] with q hq
  by_cases hqU : q ∈ levelSlice σ J x
  · rw [indicator_of_mem hqU, indicator_of_mem hqU]
    exact hq hqU
  · rw [indicator_of_notMem hqU, indicator_of_notMem hqU]

/-- The slice embedding intertwines right translation by `η a` on the slice quotient with
right translation by `(a, 1)` on `Λ \ (G₁ × G(𝔸_f))`. -/
theorem levelSliceEmbedding_rightRegular (a : normOne σ)
    (φ : Lp ℂ 2 (levelSliceMeasure σ η J x ν)) :
    levelSliceEmbedding σ η J x ν (quotientRightRegular (levelSliceSubgroup σ η J x)
        (levelSliceMeasure σ η J x ν) (levelSliceMeasure_rightInvariant σ η J x ν hν) (η a) φ) =
      quotientRightRegular Λ ν hν ((a, 1) : H) (levelSliceEmbedding σ η J x ν φ) := by
  let g : H := (a, 1)
  have hU := (isOpen_levelSlice σ J x).measurableSet
  apply Lp.ext
  refine (levelSliceEmbedding_coeFn σ η J x ν _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (quotientRightRegular_coeFn Λ ν hν g _).symm
  have h1 : (levelSliceEmbedding σ η J x ν φ : LeftQuotient (rationalSubgroup σ) → ℂ) ∘
      rightTranslate Λ g =ᵐ[ν]
        (levelSlice σ J x).indicator (φ ∘ levelSliceProj σ η J x) ∘ rightTranslate Λ g :=
    (hν g).quasiMeasurePreserving.ae_eq_comp (levelSliceEmbedding_coeFn σ η J x ν φ)
  refine Filter.EventuallyEq.trans ?_ h1.symm
  have h2 := (measurePreserving_levelSliceProj σ η J x ν).quasiMeasurePreserving.ae_eq_comp
    (quotientRightRegular_coeFn (levelSliceSubgroup σ η J x) (levelSliceMeasure σ η J x ν)
      (levelSliceMeasure_rightInvariant σ η J x ν hν) (η a) φ)
  have h2' := (ae_restrict_iff' hU).mp h2
  filter_upwards [h2'] with q hq
  by_cases hqU : q ∈ levelSlice σ J x
  · have hgU : rightTranslate Λ g q ∈ levelSlice σ J x :=
      (rightTranslate_real_mem_levelSlice_iff σ J x a q).mpr hqU
    rw [indicator_of_mem hqU]
    simp only [Function.comp_apply]
    rw [indicator_of_mem hgU]
    refine (hq hqU).trans ?_
    simp only [Function.comp_apply]
    exact congrArg φ (levelSliceProj_rightTranslate σ η J x a hqU).symm
  · have hgU : rightTranslate Λ g q ∉ levelSlice σ J x :=
      fun h => hqU ((rightTranslate_real_mem_levelSlice_iff σ J x a q).mp h)
    rw [indicator_of_notMem hqU]
    simp only [Function.comp_apply]
    rw [indicator_of_notMem hgU]

/-- Orbits of right translation on `L²` of the slice quotient are continuous, because the slice
embedding is an isometry carrying them to orbits of right translation on `L²(ν)`. -/
theorem continuous_levelSliceRightRegular_apply [R1Space (LeftQuotient (rationalSubgroup σ))]
    [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν]
    (φ : Lp ℂ 2 (levelSliceMeasure σ η J x ν)) :
    Continuous fun u : G' => quotientRightRegular (levelSliceSubgroup σ η J x)
      (levelSliceMeasure σ η J x ν) (levelSliceMeasure_rightInvariant σ η J x ν hν) u φ := by
  rw [(levelSliceEmbedding σ η J x ν).isometry.isEmbedding.isInducing.continuous_iff]
  let e : G' → H := fun u => (η.symm u, 1)
  have he : Continuous e :=
    (η.symm.continuous.prodMk continuous_const : Continuous fun u : G' => (η.symm u, (1 : Gf)))
  have hcomp : (levelSliceEmbedding σ η J x ν) ∘ (fun u : G' => quotientRightRegular
      (levelSliceSubgroup σ η J x) (levelSliceMeasure σ η J x ν)
      (levelSliceMeasure_rightInvariant σ η J x ν hν) u φ) =
      (fun g : H => quotientRightRegular Λ ν hν g (levelSliceEmbedding σ η J x ν φ)) ∘ e := by
    funext u
    have h := levelSliceEmbedding_rightRegular σ η J x ν hν (η.symm u) φ
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    exact h
  rw [hcomp]
  exact (continuous_quotientRightRegular_apply Λ ν hν _).comp he

end SliceMeasure

end Langlands.Shimura.KottwitzGlobal
