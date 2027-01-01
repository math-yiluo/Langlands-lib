import Langlands.Endoscopy.LieTrace.ConicGermReduction
import Langlands.Endoscopy.Tempered.ShellDescentProof
import Langlands.HarmonicAnalysis.Distribution.TensorProduct
import Langlands.Analysis.Local.WeylChartCoordinates
import Langlands.Analysis.NonarchimedeanChangeOfVariables

/-! # Isometric charts and the distribution on a transverse space -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.ConicDescent
open Filter MeasureTheory Metric Set HarmonicAnalysis HarmonicAnalysis.Distribution
open Hecke.TestFunction (pullback)
open scoped _root_.Topology NNReal

section Metric
variable {X : Type} [NormedAddCommGroup X]

theorem period (f : SchwartzBruhat X) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : X, dist x y ≤ r → f x = f y := by
  let S := {p : X × X | f (p.1 + p.2) = f p.1}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have h := (IsLocallyConstant.iff_eventually_eq _).mp f.locallyConstant
    filter_upwards [(continuous_fst.add continuous_snd).continuousAt (h (p.1 + p.2)),
      continuous_fst.continuousAt (h p.1)] with q hq hq'
    exact hq.trans ((show f (p.1 + p.2) = f p.1 from hp).trans hq'.symm)
  have hsub : tsupport f ×ˢ ({0} : Set X) ⊆ S := by
    rintro ⟨x,y⟩ ⟨_, hy⟩
    change y = 0 at hy
    simp [S, hy]
  obtain ⟨_,V,_,hv,hu,hv0,hs⟩ := generalized_tube_lemma f.hasCompactSupport
    isCompact_singleton ho hsub
  obtain ⟨r,hr,hrv⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hv0 rfl))
  have he (x y : X) (hx : f x ≠ 0) (h : dist y x ≤ r) : f y = f x := by
    have hm : y - x ∈ V := hrv (by rwa [mem_closedBall_zero_iff, ← dist_eq_norm])
    have he : f (x + (y - x)) = f x := hs (show (x,y-x) ∈ _ ×ˢ _ from
      ⟨hu (subset_tsupport f hx),hm⟩)
    rwa [add_sub_cancel] at he
  refine ⟨r,hr,fun x y h => ?_⟩
  by_cases hy : f y = 0
  · by_cases hx : f x = 0
    · rw [hx, hy]
    · exact (he x y hx ((dist_comm y x).le.trans h)).symm
  exact he y x hy h

variable [IsUltrametricDist X] [ProperSpace X]

def ballGroup (X : Type) [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 < r) : AddSubgroup X :=
  (IsUltrametricDist.closedBall_openAddSubgroup X hr).toAddSubgroup

omit [ProperSpace X] in
theorem groupOpen {r : ℝ} (hr : 0 < r) : IsOpen (ballGroup X hr : Set X) :=
  IsUltrametricDist.isOpen_closedBall 0 hr.ne'

theorem groupCompact {r : ℝ} (hr : 0 < r) : IsCompact (ballGroup X hr : Set X) :=
  isCompact_closedBall _ _

def ballTest {r : ℝ} (hr : 0 < r) (x : X) : SchwartzBruhat X :=
  latticeCosetTest (ballGroup X hr) (groupOpen hr) (groupCompact hr) x

theorem ballTest_apply {r : ℝ} (hr : 0 < r) (x y : X) :
    ballTest hr x y = if dist y x ≤ r then 1 else 0 := by
  classical
  rw [ballTest, latticeCosetTest_apply]
  apply if_congr _ rfl rfl
  rw [← sub_eq_zero, ← map_sub]
  refine (QuotientAddGroup.eq_zero_iff (N := ballGroup X hr) (y-x)).trans ?_
  change y - x ∈ closedBall (0 : X) r ↔ _
  rw [mem_closedBall_zero_iff, dist_eq_norm]

omit [ProperSpace X] in
private theorem close_iff {x y z : X} {r : ℝ} (h : dist x y ≤ r) :
    dist x z ≤ r ↔ dist y z ≤ r := by
  constructor
  · intro hx
    exact (IsUltrametricDist.dist_triangle_max y x z).trans (max_le ((dist_comm y x).le.trans h) hx)
  · intro hy
    exact (IsUltrametricDist.dist_triangle_max x y z).trans (max_le h hy)

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

theorem ballIntegral {r : ℝ} (hr : 0 < r) (x : X) :
    ofMeasure μ (ballTest hr x) = (μ.real (closedBall (0 : X) r) : ℂ) := by
  rw [ofMeasure_apply, ← integral_add_left_eq_self _ x]
  have he : (fun y => ballTest hr x (x + y)) = (closedBall (0 : X) r).indicator
      (fun _ => (1 : ℂ)) := by
    funext y
    simp [ballTest_apply, Set.indicator, dist_eq_norm]
  rw [he, integral_indicator isClosed_closedBall.measurableSet, setIntegral_const]
  simp

theorem ballIntegral_ne {r : ℝ} (hr : 0 < r) (x : X) :
    ofMeasure μ (ballTest hr x) ≠ 0 := by
  rw [ballIntegral]
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds
    (closedBall_mem_nhds (0 : X) hr)).ne' (isCompact_closedBall _ _).measure_lt_top.ne).ne'

end Metric

section Patch
variable {F X : Type} [NontriviallyNormedField F] [NormedAddCommGroup X]
    [IsUltrametricDist X] [ProperSpace X] [NormedSpace F X] [MeasurableSpace X] [BorelSpace X]

private theorem patch (μ : Measure X) [μ.IsAddHaarMeasure] {q : X → X} (hq : q 0 = 0)
    (hd : HasStrictFDerivAt q (ContinuousLinearMap.id F X) 0) :
    ∃ Q : X ≃ₜ X, Isometry Q ∧ MeasurePreserving Q μ μ ∧ Q =ᶠ[𝓝 0] q := by
  classical
  obtain ⟨R,hR,hr⟩ := Analysis.local_map_restrict_eq_of_hasStrictFDerivAt μ
    (ContinuousLinearEquiv.refl F X) hd
  obtain ⟨s, hs, ha⟩ := hd.approximates_deriv_on_nhds (c := 1/2) (Or.inr (by norm_num))
  obtain ⟨r,hr0,hrs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hs (closedBall_mem_nhds (0 : X) hR))
  let t := min r R
  have ht := lt_min hr0 hR
  let B := closedBall (0 : X) t
  obtain ⟨hb,hm⟩ := hr t ⟨ht,min_le_right _ _⟩
  change BijOn q B (id '' closedBall (q 0) t) at hb
  rw [hq, image_id] at hb
  change (μ.restrict B).map q = (μ.map id).restrict (q '' B) at hm
  rw [Measure.map_id, hb.image_eq] at hm
  have hdist (x y : X) (hx : x ∈ B) (hy : y ∈ B) : dist (q x) (q y) = dist x y := by
    by_cases he : x = y
    · simp [he]
    have hbs : B ⊆ s := (closedBall_subset_closedBall (min_le_left _ _)).trans
      (hrs.trans inter_subset_left)
    have hlt : ‖q x - q y - (x - y)‖ < ‖x - y‖ :=
      (ha x (hbs hx) y (hbs hy)).trans_lt
        (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr he)) (by norm_num))
    rw [dist_eq_norm, dist_eq_norm, ← sub_add_cancel (q x - q y) (x - y),
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]
  let f := B.piecewise q id
  have hcross (x y : X) (hx : x ∈ B) (hy : y ∉ B) : dist (f x) (f y) = dist x y := by
    have e (z : X) (hz : z ∈ B) : dist z y = dist 0 y := by
      have h : dist z 0 < dist 0 y := lt_of_le_of_lt hz (by
        rw [dist_comm]; exact lt_of_not_ge hy)
      rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ 0 _ h.ne, max_eq_right h.le]
    rw [show f x = q x from piecewise_eq_of_mem _ _ _ hx,
      show f y = y from piecewise_eq_of_notMem _ _ _ hy, e x hx, e _ (hb.mapsTo hx)]
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · simpa only [f, piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ hy] using hdist x y hx hy
    · exact hcross x y hx hy
    · rw [dist_comm, hcross y x hy hx, dist_comm]
    · simp [f,hx,hy]
  have hon : EqOn f q B := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hoff : EqOn f id Bᶜ := fun _ hx => piecewise_eq_of_notMem _ _ _ hx
  have hsur : Function.Surjective f := fun y => by
    by_cases hy : y ∈ B
    · obtain ⟨x,hx,he⟩ := hb.surjOn hy
      exact ⟨x,(hon hx).trans he⟩
    exact ⟨y,hoff hy⟩
  let Q : X ≃ᵢ X := ⟨Equiv.ofBijective f ⟨hi.injective, hsur⟩, hi⟩
  refine ⟨Q.toHomeomorph, hi, ⟨hi.continuous.measurable, ?_⟩,
    mem_of_superset (closedBall_mem_nhds 0 ht) (fun _ hx => hon hx)⟩
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have h1 : (μ.restrict B).map f = μ.restrict B :=
    (Measure.map_congr (ae_restrict_of_forall_mem hB fun _ hx => hon hx)).trans hm
  have h2 : (μ.restrict Bᶜ).map f = μ.restrict Bᶜ :=
    (Measure.map_congr (ae_restrict_of_forall_mem hB.compl fun _ hx => hoff hx)).trans Measure.map_id
  change μ.map f = μ
  calc
    _ = (μ.restrict B + μ.restrict Bᶜ).map f := by rw [Measure.restrict_add_restrict_compl hB]
    _ = μ := by rw [Measure.map_add _ _ hi.continuous.measurable,h1,h2,Measure.restrict_add_restrict_compl hB]

end Patch

section Factor
variable {P H : Type} [NormedAddCommGroup P] [NormedAddCommGroup H]
    [IsUltrametricDist P] [IsUltrametricDist H] [ProperSpace P] [ProperSpace H]

theorem ball_prod {r : ℝ} (hr : 0 < r) (x : P) (y : H) :
    ballTest hr (x,y) = SchwartzBruhat.tensor (ballTest hr x) (ballTest hr y) := by
  apply Hecke.TestFunction.ext
  rintro ⟨p,h⟩
  change _ = ballTest hr x p * ballTest hr y h
  simp only [ballTest_apply, Prod.dist_eq, max_le_iff]
  split_ifs <;> simp_all

theorem test_cosets {r : ℝ} (hr : 0 < r) (T : Distribution P) (f : SchwartzBruhat P)
    (hf : ∀ x y : P, dist x y ≤ r → f x = f y)
    (ht : ∀ x : P, f x ≠ 0 → T (ballTest hr x) = 0) : T f = 0 := by
  apply Tempered.ShellDescent.cosets (ballGroup P hr) (groupOpen hr) (groupCompact hr) T f _ ht
  intro t ht' x
  apply hf
  simpa only [dist_eq_norm,add_sub_cancel_left] using
    (mem_closedBall_zero_iff.mp (show t ∈ closedBall (0 : P) r from ht'))

variable {T : Distribution (P × H)} {Q : (P × H) ≃ₜ (P × H)} {R : ℝ}

private theorem move_ball (hi : Isometry Q)
    (hz : ∀ y : H, ‖y‖ ≤ R → Q (0,y) = (0,y))
    {p : P} {g : (P × H) ≃ₜ (P × H)} (hg : Isometry g) (ht : pushforward g T = T)
    (hq : ∀ y : H, ‖y‖ ≤ R → Q (p,y) = g (0,y))
    {r : ℝ} (hr : 0 < r) (f : SchwartzBruhat H)
    (hf : ∀ x y : H, dist x y ≤ r → f x = f y) (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ R) :
    pushforward Q.symm T (SchwartzBruhat.tensor (ballTest hr p) f) =
      pushforward Q.symm T (SchwartzBruhat.tensor (ballTest hr 0) f) := by
  let W := pushforward Q.symm T
  let L (x : P) := W.comp (SchwartzBruhat.tensorBilinear (ballTest hr x))
  suffices (L p - L 0) f = 0 from sub_eq_zero.mp this
  apply test_cosets hr _ f hf
  intro y hy
  change W (SchwartzBruhat.tensor (ballTest hr p) (ballTest hr y)) -
    W (SchwartzBruhat.tensor (ballTest hr 0) (ballTest hr y)) = 0
  rw [sub_eq_zero, ← ball_prod, ← ball_prod]
  change T (pullback Q.symm _) = T (pullback Q.symm _)
  conv_lhs => rw [← ht]
  rw [pushforward_apply]
  congr 1
  apply Hecke.TestFunction.ext
  intro z
  simp only [Hecke.TestFunction.pullback_apply, ballTest_apply]
  rw [← hi.dist_eq (Q.symm (g z)) (p,y), ← hi.dist_eq (Q.symm z) (0,y),
    Q.apply_symm_apply, Q.apply_symm_apply, hq y (hs y hy), hz y (hs y hy), hg.dist_eq]

variable [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]

private theorem factor (hR : 0 < R) (hi : Isometry Q)
    (hz : ∀ y : H, ‖y‖ ≤ R → Q (0,y) = (0,y))
    (hg : ∀ p : P, ‖p‖ ≤ R → ∃ g : (P × H) ≃ₜ (P × H), Isometry g ∧
      pushforward g T = T ∧ ∀ y : H, ‖y‖ ≤ R → Q (p,y) = g (0,y)) :
    ∃ D : Distribution H, ∀ a : SchwartzBruhat P, (∀ x, a x ≠ 0 → ‖x‖ ≤ R) →
      ∀ f : SchwartzBruhat H, (∀ y, f y ≠ 0 → ‖y‖ ≤ R) →
      pushforward Q.symm T (SchwartzBruhat.tensor a f) = ofMeasure μ a * D f := by
  let W := pushforward Q.symm T
  let u := ballTest hR (0 : P)
  refine ⟨(ofMeasure μ u)⁻¹ • W.comp (SchwartzBruhat.tensorBilinear u), ?_⟩
  intro a ha f hf
  let L := W.comp (SchwartzBruhat.tensorBilinear.flip f)
  obtain ⟨s,hs,hsa⟩ := period a
  obtain ⟨t,ht,htf⟩ := period f
  let r := min R (min s t)
  have hr : 0 < r := lt_min hR (lt_min hs ht)
  let c := L (ballTest hr 0) / ofMeasure μ (ballTest hr 0)
  have he (b : SchwartzBruhat P) (hb : ∀ x, b x ≠ 0 → ‖x‖ ≤ R)
      (hb' : ∀ x y : P, dist x y ≤ r → b x = b y) : L b = c * ofMeasure μ b := by
    suffices (L - c • ofMeasure μ) b = 0 from sub_eq_zero.mp this
    apply test_cosets hr _ b hb'
    intro p hp
    obtain ⟨g, hgi, hgt, hq⟩ := hg p (hb p hp)
    have e : L (ballTest hr p) = L (ballTest hr 0) := move_ball hi hz hgi hgt hq hr f
      (fun x y h => htf x y (h.trans (min_le_of_right_le (min_le_right _ _)))) hf
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,e,
      ballIntegral, ← ballIntegral μ hr (0 : P), div_mul_cancel₀ _ (ballIntegral_ne μ hr _),sub_self]
  have hu : L u = c * ofMeasure μ u := by
    apply he
    · intro x hx
      by_contra hn
      simp [u,ballTest_apply,hn] at hx
    intro x y h
    simp only [u,ballTest_apply,close_iff (h.trans (min_le_left R (min s t))) (z := 0)]
  change L a = ofMeasure μ a * ((ofMeasure μ u)⁻¹ * L u)
  rw [he a ha (fun x y h => hsa x y (h.trans (min_le_of_right_le (min_le_left _ _)))),hu,
    mul_comm c (ofMeasure μ u), inv_mul_cancel_left₀ (ballIntegral_ne μ hR (0 : P)),mul_comm]

end Factor

open ConicGerm
section Density
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem transport {μ : Measure X} (e : X ≃ₜ Y) {T : Distribution X} {x : X}
    (h : DensityAt μ T x) : DensityAt (μ.map e) (pushforward e T) (e x) := by
  obtain ⟨U,ho,hx,d,hi,he⟩ := h
  refine ⟨e.symm ⁻¹' U,ho.preimage e.symm.continuous,by simpa, d ∘ e.symm, ?_, ?_⟩
  · apply (integrable_map_equiv e.toMeasurableEquiv _).mpr
    simpa [Function.comp_def] using hi
  intro f hf
  rw [pushforward_apply, he _ (by
    intro y hy
    have : e.symm (e y) ∈ U := hf (show e y ∈ Function.support f from hy)
    simpa using this)]
  change _ = ∫ y, f y * d (e.symm y) ∂μ.map e.toMeasurableEquiv
  rw [integral_map_equiv]
  simp

omit [BorelSpace X] in
theorem scale {μ : Measure X} {T : Distribution X} {x : X} (c : ℂ)
    (h : DensityAt μ T x) : DensityAt μ (c • T) x := by
  obtain ⟨U,ho,hx,d,hi,he⟩ := h
  refine ⟨U,ho,hx,fun y => c * d y,hi.const_mul _,fun f hf => ?_⟩
  rw [LinearMap.smul_apply,smul_eq_mul,he f hf,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

private theorem mul_int {μ : Measure X} {d : X → ℂ} (hd : Integrable d μ)
    (f : SchwartzBruhat X) : Integrable (fun x => f x * d x) μ := by
  obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  exact hd.bdd_mul f.continuous.aestronglyMeasurable (Eventually.of_forall hM)

private def intForm {μ : Measure X} {d : X → ℂ} (hd : Integrable d μ) : Distribution X where
  toFun f := ∫ x, f x * d x ∂μ
  map_add' f g := by
    simp only [Submodule.coe_add,Pi.add_apply,add_mul]
    exact integral_add (mul_int hd f) (mul_int hd g)
  map_smul' c f := by
    simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,RingHom.id_apply]
    exact integral_const_mul _ _

end Density

section Chart
variable {P H : Type} [NormedAddCommGroup P] [NormedAddCommGroup H]
    [IsUltrametricDist P] [IsUltrametricDist H] [ProperSpace P] [ProperSpace H]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure P) (ν : Measure H) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

private theorem lift_density {W : Distribution (P × H)} {D : Distribution H}
    {R : ℝ} (hR : 0 < R)
    (hW : ∀ a : SchwartzBruhat P, (∀ x, a x ≠ 0 → ‖x‖ ≤ R) →
      ∀ f : SchwartzBruhat H, (∀ y, f y ≠ 0 → ‖y‖ ≤ R) →
      W (SchwartzBruhat.tensor a f) = ofMeasure μ a * D f)
    (hD : DensityAt ν D 0) : DensityAt (μ.prod ν) W 0 := by
  obtain ⟨U,ho,h0,d,hi,he⟩ := hD
  obtain ⟨s,hs,hsu⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds h0) (closedBall_mem_nhds (0 : H) hR))
  let B := closedBall (0 : P) R
  let u := ballTest hR (0 : P)
  have hd := (test_integrable μ u).mul_prod hi
  refine ⟨B ×ˢ closedBall (0 : H) s, (IsUltrametricDist.isOpen_closedBall 0 hR.ne').prod
    (IsUltrametricDist.isOpen_closedBall 0 hs.ne'),
    ⟨mem_closedBall_self hR.le,mem_closedBall_self hs.le⟩,_,hd,fun f hf => ?_⟩
  obtain ⟨t,ht,hf'⟩ := period f
  let r := min R (min s t)
  have hr : 0 < r := lt_min hR (lt_min hs ht)
  suffices (W - intForm hd) f = 0 from sub_eq_zero.mp this
  apply test_cosets hr _ f (fun x y h => hf' x y (h.trans (min_le_of_right_le (min_le_right _ _))))
  rintro ⟨p,y⟩ hz
  obtain ⟨hp,hy⟩ := hf hz
  have hP (v : P) (hv : ballTest hr p v ≠ 0) : ‖v‖ ≤ R := by
    have h : dist v p ≤ r := by by_contra hn; simp [ballTest_apply,hn] at hv
    exact mem_closedBall_zero_iff.mp ((close_iff (h.trans (min_le_left R (min s t)))).mpr hp)
  have hH (v : H) (hv : ballTest hr y v ≠ 0) : v ∈ U ∩ closedBall (0 : H) R := by
    have h : dist v y ≤ r := by by_contra hn; simp [ballTest_apply,hn] at hv
    exact hsu ((close_iff (h.trans (min_le_of_right_le (min_le_left s t)))).mpr hy)
  rw [LinearMap.sub_apply,sub_eq_zero,ball_prod,hW _ hP _ (fun v hv =>
    mem_closedBall_zero_iff.mp (hH v hv).2),he _ (fun v hv => (hH v hv).1),ofMeasure_apply,
    ← integral_prod_mul]
  change _ = ∫ z : P × H, (ballTest hr p z.1 * ballTest hr y z.2) * (u z.1 * d z.2) ∂μ.prod ν
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz' : ballTest hr p z.1 = 0
  · simp [hz']
  have hu : u z.1 = 1 := by simp [u, ballTest_apply,hP _ hz']
  rw [hu,one_mul,mul_assoc]

variable {F : Type} [NontriviallyNormedField F] [NormedSpace F P] [NormedSpace F H]

theorem chart {T : Distribution (P × H)} {q : P × H → P × H}
    (hd : HasStrictFDerivAt q (ContinuousLinearMap.id F (P × H)) 0)
    (hz : ∀ y, q (0,y) = (0,y))
    (hg : ∀ᶠ p in 𝓝 (0 : P), ∃ g : (P × H) ≃ₜ (P × H), Isometry g ∧
      pushforward g T = T ∧ ∀ y : H, q (p,y) = g (0,y)) :
    ∃ (Q : (P × H) ≃ₜ (P × H)) (D : Distribution H) (R : ℝ), 0 < R ∧
      Isometry Q ∧ HasStrictFDerivAt Q (ContinuousLinearMap.id F (P × H)) 0 ∧
      (∀ y : H, ‖y‖ ≤ R → Q (0,y) = (0,y)) ∧
      (∀ a : SchwartzBruhat P, (∀ x, a x ≠ 0 → ‖x‖ ≤ R) →
        ∀ f : SchwartzBruhat H, (∀ y, f y ≠ 0 → ‖y‖ ≤ R) →
        pushforward Q.symm T (SchwartzBruhat.tensor a f) = ofMeasure μ a * D f) ∧
      (DensityAt ν D 0 → DensityAt (μ.prod ν) T 0) := by
  obtain ⟨Q,hi,hm,hq⟩ := patch (μ.prod ν) (hz 0) hd
  obtain ⟨s,hs,hsq⟩ := nhds_basis_closedBall.mem_iff.mp hq
  obtain ⟨t,ht,hg'⟩ := nhds_basis_closedBall.mem_iff.mp hg
  let R := min s t
  have hR : 0 < R := lt_min hs ht
  have h (p : P) (hp : ‖p‖ ≤ R) (y : H) (hy : ‖y‖ ≤ R) : Q (p,y) = q (p,y) := by
    apply hsq
    rw [mem_closedBall_zero_iff,Prod.norm_def]
    exact (max_le hp hy).trans (min_le_left _ _)
  have h0 (y : H) (hy : ‖y‖ ≤ R) : Q (0,y) = (0,y) :=
    (h 0 (by simpa using hR.le) y hy).trans (hz y)
  obtain ⟨D,hD⟩ := factor μ (T := T) hR hi h0 (fun p hp => by
    obtain ⟨g,hgi,hgt,he⟩ := hg' (mem_closedBall_zero_iff.mpr (hp.trans (min_le_right _ _)))
    exact ⟨g,hgi,hgt,fun y hy => (h p hp y hy).trans (he y)⟩)
  refine ⟨Q,D,R,hR,hi,hd.congr_of_eventuallyEq hq.symm,h0,hD,fun hden => ?_⟩
  have he := transport Q (lift_density μ ν hR hD hden)
  rw [hm.map_eq,pushforward_apply_symm,show Q 0 = 0 from h0 0 (by simpa using hR.le)] at he
  exact he

end Chart
end Langlands.Endoscopy.LieTrace.ConicDescent
