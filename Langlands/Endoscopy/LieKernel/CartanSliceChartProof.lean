import Langlands.Endoscopy.LieKernel.CartanSliceChart
import Langlands.Endoscopy.LieKernel.CartanSaturationChart
import Langlands.Endoscopy.LieKernel.CartanSaturationScaling
import Langlands.Endoscopy.LieKernel.WeylExpChart
import Langlands.Analysis.Local.WeylChartCoordinates
import Langlands.Galois.Local.AbsoluteDefinitions
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # Transverse charts for the volume of saturated sets -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.CartanSaturation

open Filter Set Metric MeasureTheory Measure NormedSpace
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology NNReal ENNReal

universe u v

section Exp
variable {F : Type*} [NontriviallyNormedField F] [CharZero F]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace F E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace F H] [CompleteSpace H]

private theorem sum_exp_apply {D : E →L[F] E}
    (hd : D ∈ eball 0 (expSeries F (E →L[F] E)).radius) (x : E) :
    HasSum (fun n : ℕ => ((n.factorial : F)⁻¹) • ((D ^ n) x)) (exp D x) := by
  let g := ContinuousLinearMap.apply F E x
  simpa only [Function.comp_def, map_smul, g, ContinuousLinearMap.apply_apply] using
    (expSeries_hasSum_exp_of_mem_ball' D hd).map g g.continuous

private theorem exp_intertwine {D : E →L[F] E} {A : H →L[F] H}
    (hd : D ∈ eball 0 (expSeries F (E →L[F] E)).radius)
    (ha : A ∈ eball 0 (expSeries F (H →L[F] H)).radius)
    (b : E →L[F] H) (hb : ∀ x, b (D x) = A (b x)) (x : E) :
    b (exp D x) = exp A (b x) := by
  have hp (n : ℕ) : b ((D ^ n) x) = (A ^ n) (b x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp,
        mul_apply_eq_comp, hb, ih]
  have hs := (sum_exp_apply hd x).map b b.continuous
  simp only [Function.comp_def, map_smul, hp] at hs
  exact hs.unique (sum_exp_apply ha _)

private theorem exp_mul_action {R : Type*} [NormedRing R] [NormedAlgebra F R]
    [CompleteSpace R] {D : R} (hd : D ∈ eball 0 (expSeries F R).radius)
    (hl : ContinuousLinearMap.mul F R D ∈ eball 0 (expSeries F (R →L[F] R)).radius)
    (hr : (ContinuousLinearMap.mul F R).flip D ∈ eball 0 (expSeries F (R →L[F] R)).radius)
    (x : R) : exp (ContinuousLinearMap.mul F R D) x = exp D * x ∧
      exp ((ContinuousLinearMap.mul F R).flip D) x = x * exp D := by
  have hL (n : ℕ) : ((ContinuousLinearMap.mul F R D) ^ n) x = D ^ n * x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, mul_assoc]; rfl
  have hR (n : ℕ) : (((ContinuousLinearMap.mul F R).flip D) ^ n) x = x * D ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ, mul_apply_eq_comp, ih, ← mul_assoc]; rfl
  constructor
  · have hs := sum_exp_apply hl x
    simp only [hL, ← smul_mul_assoc] at hs
    exact hs.unique ((expSeries_hasSum_exp_of_mem_ball' D hd).mul_right x)
  · have hs := sum_exp_apply hr x
    simp only [hR, ← mul_smul_comm] at hs
    exact hs.unique ((expSeries_hasSum_exp_of_mem_ball' D hd).mul_left x)

variable [IsUltrametricDist F]

omit [CompleteSpace E] in
private theorem small_exp {H : Type*} [NormedRing H] [NormedAlgebra F H] (j : E →L[F] H) :
    ∀ᶠ x in 𝓝 (0 : E), j x ∈ eball 0 (expSeries F H).radius := by
  have h := j.continuous.tendsto (0 : E)
  rw [map_zero] at h
  exact h (eball_mem_nhds _ (exponentialPositiveRadius F H))

/-- The exponential of an inner derivation preserves the bracket near zero. -/
private theorem exp_bracket (b : E →L[F] E →L[F] E)
    (hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z)) :
    ∀ᶠ x in 𝓝 (0 : E), Function.Bijective (exp (b x) : E →L[F] E) ∧
      (∀ y z, exp (b x) (b y z) = b (exp (b x) y) (exp (b x) z)) ∧
      ∀ c, b x c = 0 → exp (b x) c = c := by
  let m := ContinuousLinearMap.mul F (E →L[F] E)
  let l := m.comp b
  let r := m.flip.comp b
  filter_upwards [small_exp b, small_exp l, small_exp r, small_exp (l - r)] with x hd hl hr ha
  have hu := isUnit_exp_of_mem_ball hd
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := hu
    rw [← he]
    exact Function.bijective_iff_has_inverse.mpr ⟨(e⁻¹ : (E →L[F] E)ˣ).val,
      fun a => by change ((e⁻¹).val * e.val) a = a; simp,
      fun a => by change (e.val * (e⁻¹).val) a = a; simp⟩
  · intro y z
    have hbr : b (exp (b x) y) = exp ((l - r) x) (b y) := by
      apply exp_intertwine hd ha
      intro u
      ext v
      change b (b x u) v = b x (b u v) - b u (b x v)
      rw [hb, add_sub_cancel_right]
    have hcomm : Commute (r x) ((l - r) x) := by
      rw [_root_.sub_apply]
      refine Commute.sub_right ?_ (Commute.refl _)
      show r x * l x = l x * r x
      ext v w
      rfl
    have heq : exp (l x) = exp (r x) * exp ((l - r) x) := by
      rw [← exp_add_of_commute_of_mem_ball hcomm hr ha, _root_.sub_apply,
        add_sub_cancel]
    have key : exp (b x) * b y = b (exp (b x) y) * exp (b x) := by
      rw [← (exp_mul_action hd hl hr (b y)).1, ← (exp_mul_action hd hl hr (b (exp (b x) y))).2]
      change exp (l x) (b y) = exp (r x) (b (exp (b x) y))
      rw [heq, mul_apply_eq_comp, hbr]
    exact DFunLike.congr_fun key z
  · intro c hc
    have he : exp (b x) c = exp (0 : E →L[F] E) c := by
      apply (sum_exp_apply hd c).unique
      have hz : (0 : E →L[F] E) ∈ eball 0 (expSeries F (E →L[F] E)).radius :=
        mem_eball_self (exponentialPositiveRadius F _)
      have hp (n : ℕ) : ((b x) ^ n) c = ((0 : E →L[F] E) ^ n) c := by
        cases n with
        | zero => rfl
        | succ n => simp [pow_succ, hc]
      simpa only [hp] using sum_exp_apply hz c
    simpa using he

end Exp

section Volume
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Restriction to a compact chart permits an outer measure identity, even when
the subset of the chart under consideration is not known to be measurable. -/
private theorem compact_map (μ : Measure X) {P : Set X} (hp : IsCompact P)
    {f : X → Y} (hc : ContinuousOn f P) (hi : InjOn f P)
    {Q : Set X} (hq : Q ⊆ P) :
    (μ.restrict P).map f (f '' Q) = μ Q := by
  let i := (Subtype.val : P → X)
  let ρ := μ.comap i
  have : CompactSpace P := isCompact_iff_compactSpace.mp hp
  have he : MeasurableEmbedding (f ∘ i) :=
    ((continuousOn_iff_continuous_domRestrict.mp hc).isClosedEmbedding
      (fun a b h => Subtype.ext (hi a.property b.property h))).measurableEmbedding
  have hmap : ρ.map i = μ.restrict P := map_comap_subtype_coe hp.measurableSet μ
  have hf : AEMeasurable f (ρ.map i) := by
    rw [hmap]
    exact hc.aemeasurable hp.measurableSet
  have hset : i '' ((f ∘ i) ⁻¹' (f '' Q)) = Q := by
    ext x
    constructor
    · rintro ⟨a, ⟨b, hb, e⟩, rfl⟩
      exact (show b = i a from hi (hq hb) a.property e) ▸ hb
    · exact fun hx => ⟨⟨x, hq hx⟩, ⟨x, hx, rfl⟩, rfl⟩
  rw [← hmap, hf.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable,
    he.map_apply, show ρ = μ.comap i from rfl,
    (MeasurableEmbedding.subtype_coe hp.measurableSet).comap_apply]
  exact congrArg μ hset

end Volume

section Chart
variable {F : Type*} [NontriviallyNormedField F]
  {E R W : Type*} [NormedAddCommGroup E] [NormedSpace F E]
  [NormedAddCommGroup R] [NormedSpace F R] [NormedAddCommGroup W] [NormedSpace F W]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace R] [BorelSpace R]
  [MeasurableSpace W] [BorelSpace W] [ProperSpace R] [ProperSpace W] [ProperSpace E]
  [IsUltrametricDist R] [IsUltrametricDist W]

private theorem chart_boxes (μ : Measure E) [μ.IsAddHaarMeasure]
    (τ : Measure R) [τ.IsAddHaarMeasure] (σ : Measure W) [σ.IsAddHaarMeasure]
    (S : (R × W) ≃L[F] E) {f : R × W → E} (hd : HasStrictFDerivAt f (S : R × W →L[F] E) 0)
    {U : Set W} (hu : U ∈ 𝓝 0) {N : Set R} (hn : N ∈ 𝓝 0) :
    ∃ (A : Set R) (V : Set W), IsCompact A ∧ A ∈ 𝓝 0 ∧ A ⊆ N ∧
      IsCompact V ∧ IsOpen V ∧ (0 : W) ∈ V ∧ V ⊆ U ∧ ContinuousOn f (A ×ˢ V) ∧
      ∃ c : ℝ≥0, 0 < c ∧ ∀ Q ⊆ A ×ˢ V, μ (f '' Q) = (c : ℝ≥0∞) * (τ.prod σ) Q := by
  let ρ := τ.prod σ
  have : (ρ.map S).IsAddHaarMeasure := S.isAddHaarMeasure_map ρ
  obtain ⟨r, hr, hloc⟩ :=
    Langlands.Analysis.local_map_restrict_eq_of_hasStrictFDerivAt ρ S hd
  obtain ⟨s, hs, hg⟩ := hd.approximates_deriv_on_nhds (c := 1) (.inr one_pos)
  obtain ⟨t, ht, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hs (prod_mem_nhds hn hu) : s ∩ (N ×ˢ U) ∈ 𝓝 (0 : R × W))
  let d := min r t
  have hd0 : 0 < d := lt_min hr ht
  let A := closedBall (0 : R) d
  let V := closedBall (0 : W) d
  have ha0 : 0 ∈ A := mem_closedBall_self hd0.le
  have hv0 : 0 ∈ V := mem_closedBall_self hd0.le
  have he : A ×ˢ V = closedBall (0 : R × W) d := closedBall_prod_same _ _ _
  have hbox : A ×ˢ V ⊆ s ∩ (N ×ˢ U) := by
    rw [he]
    exact (closedBall_subset_closedBall (min_le_right r t)).trans hsub
  have hc := hg.continuousOn.mono (hbox.trans inter_subset_left)
  let c := addHaarScalarFactor μ (ρ.map S)
  refine ⟨A, V, isCompact_closedBall _ _, closedBall_mem_nhds _ hd0,
    fun a ha => (hbox (show (a, 0) ∈ A ×ˢ V from ⟨ha, hv0⟩)).2.1,
    isCompact_closedBall _ _, IsUltrametricDist.isOpen_closedBall _ hd0.ne', hv0,
    fun w hw => (hbox (show (0, w) ∈ A ×ˢ V from ⟨ha0, hw⟩)).2.2, hc, c,
    addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, fun Q hQ => ?_⟩
  have hp : IsCompact (A ×ˢ V) := he.symm ▸ isCompact_closedBall _ _
  obtain ⟨hbij, hmap⟩ := hloc d ⟨hd0, min_le_left _ _⟩
  rw [← he] at hbij hmap
  have hm := compact_map ρ hp hc hbij.injOn hQ
  rw [hmap, restrict_apply' (hp.image_of_continuousOn hc).measurableSet,
    inter_eq_self_of_subset_left (image_mono hQ)] at hm
  rw [isAddLeftInvariant_eq_smul μ (ρ.map S), Measure.smul_apply, hm]
  rfl

end Chart

section Slice
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
  [ProperSpace F] {E : Type*} [NormedAddCommGroup E] [NormedSpace F E]
  [FiniteDimensional F E] [IsUltrametricDist E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 600000 in
private theorem transverse (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : E →L[F] E →L[F] E) (saturation : Set E → Set E)
    (hsub : ∀ B, B ⊆ saturation B)
    (hinv : ∀ᶠ x in 𝓝 0, ∀ y B, exp (b x) y ∈ saturation B ↔ y ∈ saturation B)
    (z : E) (R W : Submodule F E) (hRW : IsCompl R W)
    (j : R →L[F] E) (hj : ∀ r : R, b (j r) z = r.val)
    (σ : Measure W) [σ.IsAddHaarMeasure] (U : Set W) (hu : U ∈ 𝓝 0) :
    ∃ V : Set W, IsCompact V ∧ IsOpen V ∧ (0 : W) ∈ V ∧ V ⊆ U ∧
      ∃ c : ℝ≥0, 0 < c ∧ ∀ D : Set W, D ⊆ V → IsCompact D →
      ∃ K : Set E, IsCompact K ∧ K ⊆ saturation ((fun w : W => z + w.val) '' D) ∧
        (D ∈ 𝓝 0 → K ∈ 𝓝 z) ∧
        ∀ B, μ (K ∩ saturation B) = (c : ℝ≥0∞) *
          σ {w ∈ D | z + w.val ∈ saturation B} := by
  have := FiniteDimensional.proper F E
  have := FiniteDimensional.proper F R
  have := FiniteDimensional.proper F W
  let τ : Measure R := addHaar
  have : τ.IsAddHaarMeasure := by unfold τ; infer_instance
  let S := (Submodule.prodEquivOfIsCompl R W hRW).toContinuousLinearEquiv
  let J := (b.comp j).comp (ContinuousLinearMap.fst F R W)
  let P := W.subtypeL.comp (ContinuousLinearMap.snd F R W)
  let f := fun p : R × W => exp (J p) (z + P p)
  have hf : f 0 = z := by simp [f]
  have hd : HasStrictFDerivAt f (S : R × W →L[F] E) 0 := by
    have hP : HasStrictFDerivAt (fun p => z + P p) P 0 :=
      (hasStrictFDerivAt_const_add_iff z).mpr P.hasStrictFDerivAt
    refine ((WeylExpChart.hasStrictFDerivAt_exp_comp J).clm_apply hP).congr_fderiv ?_
    rw [map_zero, exp_zero, map_zero, add_zero]
    apply ContinuousLinearMap.ext
    intro p
    change p.2.val + b (j p.1) z = p.1.val + p.2.val
    rw [hj, add_comm]
  have hn := j.continuous.tendsto (0 : R)
  rw [map_zero] at hn
  obtain ⟨A, V, hA, hA0, hAn, hV, hVo, hV0, hVu, hc, c, hc0, hm⟩ :=
    chart_boxes μ τ σ S hd hu (hn hinv)
  have hin (r : R) (hr : r ∈ A) (w : W) (B : Set E) :
      f (r, w) ∈ saturation B ↔ z + w.val ∈ saturation B :=
    hAn hr (z + w.val) B
  have hτ : 0 < (τ A).toNNReal :=
    ENNReal.toNNReal_pos (measure_pos_of_mem_nhds τ hA0).ne' hA.measure_lt_top.ne
  refine ⟨V, hV, hVo, hV0, hVu, c * (τ A).toNNReal, mul_pos hc0 hτ,
    fun D hD hDc => ⟨f '' (A ×ˢ D), (hA.prod hDc).image_of_continuousOn
      (hc.mono (prod_mono_right hD)), ?_, ?_, ?_⟩⟩
  · rintro _ ⟨⟨r, w⟩, ⟨hr, hw⟩, rfl⟩
    exact (hin r hr w _).mpr (hsub _ ⟨w, hw, rfl⟩)
  · intro hD0
    have hh : f '' (A ×ˢ D) ∈ Filter.map f (𝓝 (0 : R × W)) :=
      image_mem_map (prod_mem_nhds hA0 hD0)
    rw [hd.map_nhds_eq_of_equiv, hf] at hh
    exact hh
  · intro B
    let C := {w ∈ D | z + w.val ∈ saturation B}
    have he : (f '' (A ×ˢ D)) ∩ saturation B = f '' (A ×ˢ C) := by
      ext y
      constructor
      · rintro ⟨⟨⟨r,w⟩, ⟨hr,hw⟩, rfl⟩, hy⟩
        exact ⟨(r,w), ⟨hr, hw, (hin r hr w B).mp hy⟩, rfl⟩
      · rintro ⟨⟨r,w⟩, ⟨hr, hw, hy⟩, rfl⟩
        exact ⟨⟨(r,w), ⟨hr, hw⟩, rfl⟩, (hin r hr w B).mpr hy⟩
    rw [he, hm _ (prod_mono_right (show C ⊆ V from fun _ hw => hD hw.1)), prod_prod,
      ENNReal.coe_mul, ENNReal.coe_toNNReal hA.measure_lt_top.ne, mul_assoc]

end Slice

set_option maxHeartbeats 1200000 in
/-- Regular patches have open saturation. For a direct sum of any subspace of
orbit directions and a complement, the product chart compares volumes. -/
theorem chart : ChartStatement.{u,v} := by
  intro F _ _ _ _ _ L _ _ _ _ _ _ _ T
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have := IsModuleTopology.isTopologicalAddGroup F L
  have := IsModuleTopology.toContinuousSMul F L
  let d := (Module.finBasis F L).equivFun
  let e : L ≃ₜ (Fin (Module.finrank F L) → F) :=
    { d.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap d.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap d.symm.toLinearMap }
  let n := NormedAddCommGroup.induced L _ d d.injective
  let m := n.toMetricSpace.replaceTopology e.isEmbedding.eq_induced
  let nL : NormedAddCommGroup L := { n with toMetricSpace := m, dist_eq := n.dist_eq }
  let : NormedSpace F L := ⟨fun c x => by
    change ‖d (c • x)‖ ≤ ‖c‖ * ‖d x‖
    rw [map_smul, norm_smul]⟩
  let : IsUltrametricDist L := ⟨fun x y z => by
    change ‖d x - d z‖ ≤ max ‖d x - d y‖ ‖d y - d z‖
    simpa only [dist_eq_norm] using dist_triangle_max (d x) (d y) (d z)⟩
  have := FiniteDimensional.proper F L
  refine (and_iff_right_of_imp ?_).mpr ?_
  · intro hvol B δ hB
    have := FiniteDimensional.proper F T
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨_, ⟨y, hy, rfl⟩, g, hg, rfl⟩
    have hd : Weighted.lieDiscriminant F y.val ≠ 0 := by
      have h := hB.2.1
      rw [← (hB.2.2 y hy).2, Weighted.lieDiscriminantFactor] at h
      intro he
      simp [he] at h
    have hc := (WeylLinear.isCompl_ker_range hd).symm
    rw [(hB.2.2 y hy).1] at hc
    have hu : (fun w : T => y + w) ⁻¹' B ∈ 𝓝 0 := by
      have h := (show Continuous (fun w : T => y + w) from
        continuous_const.add continuous_id).tendsto (0 : T)
      exact h (hB.1.mem_nhds (by simpa using hy))
    obtain ⟨V, hVc, hVo, hV0, hVu, _, _, h⟩ :=
      hvol (addHaar : Measure L) y.val _ T le_rfl hc (addHaar : Measure T) _ hu
    obtain ⟨K, _, hK, hKn, _⟩ := h V Subset.rfl hVc
    have hmem : sat F (T.subtype '' B) ∈ 𝓝 y.val := by
      refine mem_of_superset (hKn (hVo.mem_nhds hV0)) ?_
      intro x hx
      obtain ⟨_, ⟨w, hw, rfl⟩, a, ha, hax⟩ := hK hx
      exact ⟨_, ⟨y + w, hVu hw, rfl⟩, a, ha, hax⟩
    have hg' := (g.symm.toLinearEquiv.toContinuousLinearEquiv.continuous.tendsto (g y.val))
    change Tendsto g.symm (𝓝 (g y.val)) (𝓝 (g.symm (g y.val))) at hg'
    rw [g.symm_apply_apply] at hg'
    refine mem_of_superset (hg' hmem) fun x hx => ?_
    simpa using (sat_map_iff (S := T.subtype '' B) hg (g.symm x)).mpr hx
  intro μ _ z P W hp hw σ _ U hu
  let : LieRing (Module.End F L) := LieRing.ofAssociativeRing
  let b : L →L[F] L →L[F] L :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LieAlgebra.ad F L).toLinearMap).toContinuousLinearMap
  have hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z) :=
    fun x y z => leibniz_lie x y z
  have hinv : ∀ᶠ x in 𝓝 0, ∀ y B, exp (b x) y ∈ sat F B ↔ y ∈ sat F B := by
    filter_upwards [exp_bracket b hb] with x hx
    intro y B
    let a : L →ₗ⁅F⁆ L :=
      { (exp (b x)).toLinearMap with map_lie' := fun {v w} => hx.2.1 v w }
    let g := LieEquiv.ofBijective a hx.1
    have hg : ∀ c ∈ LieAlgebra.center F L, g c = c := fun c hc =>
      hx.2.2 c ((LieModule.mem_maxTrivSubmodule F L L c).mp hc x)
    exact sat_map_iff hg y
  let a := LieAlgebra.ad F L z
  obtain ⟨s, hs⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  let i : P →ₗ[F] a.range := Submodule.inclusion hp
  let j : P →L[F] L := (-(s.comp i)).toContinuousLinearMap
  have hj : ∀ r : P, b (j r) z = r.val := by
    intro r
    change ⁅-s (i r), z⁆ = r.val
    rw [neg_lie, lie_skew]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (i r))
  have hsub : ∀ B : Set L, B ⊆ sat F B := fun _ y hy =>
    ⟨y, hy, LieEquiv.refl, fun _ _ => rfl, rfl⟩
  obtain ⟨V, hVc, hVo, hV0, hVu, c, hc, h⟩ :=
    transverse μ b (sat F) hsub hinv z P W hw j hj σ U hu
  refine ⟨V, hVc, hVo, hV0, hVu, c, hc, fun D hD hDc => ?_⟩
  obtain ⟨K, hK, hKs, hKn, hm⟩ := h D hD hDc
  exact ⟨K, hK, hKs, hKn, fun B _ _ => hm (T.subtype '' B)⟩

/-- Taking every orbit direction gives the comparison for nilpotent descent. -/
theorem sliceChart : SliceChartStatement.{u,v} := by
  intro F _ _ _ _ _ L _ _ _ _ _ _ _ T μ _ z W hw
  exact (chart T).2 μ z _ W le_rfl hw

end Langlands.Endoscopy.LieKernel.CartanSaturation
