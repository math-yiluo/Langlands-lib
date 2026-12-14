import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Analysis.SeveralComplex.Hartogs.Basic
import Langlands.Analysis.SeveralComplex.UniformSliceDivision
import Langlands.Analysis.LocallyConvexWeakIntegral
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Continuation of identities with varying vectors -/

noncomputable section
open Filter MeasureTheory Metric Set TopologicalSpace Asymptotics
open scoped Manifold Topology
set_option autoImplicit false
namespace Langlands.Analysis.Meromorphic

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [AddCommGroup V] [Module ℂ V] [UniformSpace V]
  [IsUniformAddGroup V] [ContinuousSMul ℂ V] [BaireSpace V]
  {U : Set E} {T : E → V →L[ℂ] ℂ}

private theorem exists_bound_test (T : E → V →L[ℂ] ℂ) (U : Set E) :
    ∃ a : V, ∀ x : E, (∃ M : ℝ, ∀ᶠ z in 𝓝[U] x, ‖T z a‖ ≤ M) →
      ∀ v, ∃ M : ℝ, ∀ᶠ z in 𝓝[U] x, ‖T z v‖ ≤ M := by
  obtain ⟨B,hB⟩ := exists_seq_basis E
  let A (i : ℕ × ℕ) := ⋂ z : (B i.1 ∩ U : Set E), {v : V | ‖T z v‖ ≤ (i.2 : ℝ)}
  have hc (i) : IsClosed (A i) := isClosed_iInter fun z =>
    isClosed_le (T z).continuous.norm continuous_const
  have hd (i) : Dense (frontier (A i))ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl]
    exact interior_frontier (hc i)
  obtain ⟨a, ha⟩ := (dense_iInter_of_isOpen (fun i => (isClosed_frontier (s := A i)).isOpen_compl)
    hd).nonempty
  refine ⟨a, ?_⟩
  rintro x ⟨M,hM⟩ v
  obtain ⟨O,hO,ho,hx⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hM)
  obtain ⟨_,⟨j,rfl⟩,hj,hjo⟩ := hB.exists_subset_of_mem_open hx ho
  obtain ⟨m,hm⟩ := exists_nat_gt M
  have haA : a ∈ A (j,m) := mem_iInter.mpr fun z => (hO (hjo z.property.1) z.property.2).trans hm.le
  have hai : a ∈ interior (A (j,m)) := by
    by_contra hn
    exact mem_iInter.mp ha (j,m) ⟨subset_closure haA, hn⟩
  have hev : ∀ᶠ c : ℂ in 𝓝 0, a + c • v ∈ A (j,m) := by
    have h : Continuous (fun c : ℂ => a + c • v) := by fun_prop
    exact (h.tendsto 0).eventually_mem (by simpa using mem_interior_iff_mem_nhds.mp hai)
  obtain ⟨c,hc',hc0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
  refine ⟨(m + (m : ℝ)) / ‖c‖, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hB.isOpen (mem_range_self j)).mem_nhds hj),
    self_mem_nhdsWithin] with z hz hzU
  rw [le_div_iff₀' (norm_pos_iff.mpr hc0), ← norm_smul, ← map_smul,
    show c • v = a + c • v - a by abel, map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (mem_iInter.mp hc' ⟨z,hz,hzU⟩)
    (mem_iInter.mp haA ⟨z,hz,hzU⟩))

private theorem scalar_extension {f : E → ℂ} (hf : IsMeromorphicOn 𝓘(ℂ,E) f U)
    {x : E} (hb : ∃ M : ℝ, ∀ᶠ z in 𝓝[U] x, ‖f z‖ ≤ M) :
    ∃ H : E → ℂ, DifferentiableAt ℂ H x ∧ ∀ᶠ y in 𝓝 x, Tendsto f (𝓝[U] y) (𝓝 (H y)) := by
  obtain ⟨ho,hd,hf',h⟩ := isMeromorphicOn_iff.mp hf
  obtain ⟨W,hw,hwc,hx,d,b,hd',hne,hb',he⟩ := h x
  have hg : ¬ d =ᶠ[𝓝 x] 0 := by
    intro h0
    obtain ⟨a,ha,hn⟩ := hne
    exact hn (eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hd' hw hwc.2 hx h0 ha)
  obtain ⟨S,hs,hxs,_,H,hH,_,hEq,_⟩ := exists_uniform_extension_of_division
    (num := fun z (_ : Unit) => b z) (Q := fun z _ => f z) hw hx ho hd hd' hg
    (fun _ => hb') (fun _ => hf'.continuousOn.mono inter_subset_right)
    (fun z hz _ => he z ⟨hz.2,hz.1⟩) (fun _ => hb)
  refine ⟨fun z => H z (), (hH ()).differentiableAt (hs.mem_nhds hxs), ?_⟩
  filter_upwards [hs.mem_nhds hxs] with y hy
  refine (((hH ()).differentiableAt (hs.mem_nhds hy)).continuousAt.continuousWithinAt
    (s := U)).tendsto.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hy), self_mem_nhdsWithin] with z hz hu
  exact (hEq z ⟨hz,hu⟩ ()).symm

private theorem extend_forms (hT : ∀ v, IsMeromorphicOn 𝓘(ℂ,E) (fun z => T z v) U)
    {B : Set E} (ho : IsOpen B)
    (hb : ∀ x ∈ B, ∀ v, ∃ M : ℝ, ∀ᶠ z in 𝓝[U] x, ‖T z v‖ ≤ M) :
    ∃ L : E → V →L[ℂ] ℂ, EqOn L T (B ∩ U) ∧
      ∀ v, DifferentiableOn ℂ (fun z => L z v) B := by
  classical
  have nb (x : E) : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.mp ((hT 0).2.1 x)
  have he (x : E) (hx : x ∈ B) : ∃ L : V →L[ℂ] ℂ,
      ∀ v, Tendsto (fun z => T z v) (𝓝[U] x) (𝓝 (L v)) := by
    choose H _ hH using fun v => scalar_extension (hT v) (hb x hx v)
    have ht (v) : Tendsto (fun z => T z v) (𝓝[U] x) (𝓝 (H v x)) := (hH v).self_of_nhds
    exact ⟨continuousLinearMapOfTendsto T (tendsto_pi_nhds.mpr ht), ht⟩
  let L (x : E) := if h : x ∈ B then (he x h).choose else 0
  have hL (x) (hx : x ∈ B) (v) : Tendsto (fun z => T z v) (𝓝[U] x) (𝓝 (L x v)) := by
    rw [show L x = _ from dite_eq_left hx]
    exact (he x hx).choose_spec v
  refine ⟨L, fun x hx => ContinuousLinearMap.ext fun v => ?_, fun v x hx => ?_⟩
  · exact tendsto_nhds_unique (hL x hx.1 v)
      (((isMeromorphicOn_iff.mp (hT v)).2.2.1).continuousOn x hx.2)
  · obtain ⟨H,hD,hH⟩ := scalar_extension (hT v) (hb x hx v)
    apply DifferentiableAt.differentiableWithinAt
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hx,hH] with y hy hhy
    exact tendsto_nhds_unique (hL y hy v) hhy

omit [FiniteDimensional ℂ E] in
private theorem isOpen_closure_of_boundary_denominators {S : Set E} (hs : IsOpen S)
    (h : ∀ x : E, ∃ W : Set E, IsOpen W ∧ IsConnected W ∧ x ∈ W ∧
      ∃ d : E → ℂ, DifferentiableOn ℂ d W ∧ (∃ z ∈ W, d z ≠ 0) ∧
        ∀ y ∈ W, d y ≠ 0 → y ∈ closure S → y ∈ S) :
    IsOpen (closure S) := by
  classical
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨W,hw,hwc,hxw,d,hd,hne,hb⟩ := h x
  let f (z : E) := if z ∈ S then (0 : ℂ) else d z * d z
  have hf : DifferentiableOn ℂ f W := by
    intro y hy
    apply DifferentiableAt.differentiableWithinAt
    have H := (hd.differentiableAt (hw.mem_nhds hy)).hasFDerivAt
    by_cases hz : d y = 0
    · have hsmall : (d * d) =o[𝓝 y] fun z => z - y := by
        simpa [hz] using! (hasFDerivAt_iff_isLittleO.mp (H.mul H))
      have hbnd : f =O[𝓝 y] (d * d) := isBigO_of_le _ fun z => by
        simp only [f,Pi.mul_apply]; split <;> simp only [norm_zero, norm_nonneg, le_refl]
      have hy0 : f y = 0 := by simp [f,hz]
      have hzero : HasFDerivAt f (0 : E →L[ℂ] ℂ) y := by
        rw [hasFDerivAt_iff_isLittleO]
        simpa [hy0] using hbnd.trans_isLittleO hsmall
      exact hzero.differentiableAt
    by_cases hys : y ∈ closure S
    · refine (differentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hs.mem_nhds (hb y hy hz hys)] with z hz'
      exact ite_eq_left hz'
    · refine (H.mul H).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hys] with z hz'
      exact ite_eq_right (fun ht => hz' (subset_closure ht))
  have hzero := differentiableOn_eqOn_zero_of_isPreconnected hf hw hwc.2 (hw.inter hs)
    inter_subset_left (_root_.mem_closure_iff.mp hx W hw hxw) (fun y hy => ite_eq_left hy.2)
  apply mem_of_superset (hw.mem_nhds hxw)
  apply (subset_closure_inter_ne_zero hd hw hwc.2 hne hw subset_rfl).trans
  apply closure_mono
  rintro z ⟨hz,hn⟩
  by_contra ht
  exact mul_ne_zero hn hn ((ite_eq_right ht).symm.trans (hzero hz))

/-- Pointwise convergence suffices even with a convergent input vector. -/
theorem tendsto_apply_varying {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {R : α → V →L[ℂ] ℂ} {H : V → ℂ} (hR : ∀ a, Tendsto (fun z => R z a) l (𝓝 (H a)))
    {v : α → V} {a : V} (hv : Tendsto v l (𝓝 a)) :
    Tendsto (fun z => R z (v z)) l (𝓝 (H a)) := by
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  have h := (PolynormableSpace.banach_steinhaus (𝓕 := fun i => R (u i))
    (fun b => ((hR b).comp hu).isVonNBounded_range ℂ)).equicontinuous a
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨W,hW,hb⟩ := Metric.equicontinuousAt_iff_pair.mp h _ (half_pos hε)
  filter_upwards [(hv.comp hu).eventually hW,
    Metric.tendsto_nhds.mp ((hR a).comp hu) _ (half_pos hε)] with i hi hi'
  exact lt_of_le_of_lt (dist_triangle _ (R (u i) a) _) (add_halves ε ▸
    add_lt_add (hb _ hi a (mem_of_mem_nhds hW) i) hi')


variable [Module ℝ V] [IsScalarTower ℝ ℂ V] [LocallyConvexSpace ℝ V]
  [T2Space V] [CompleteSpace V]

omit [BaireSpace V] in
private theorem weak_curve {ι : Type*} (e : ι → V →L[ℂ] ℂ)
    (hsep : ∀ a b, (∀ i, e i a = e i b) → a = b) (v : ℂ → V)
    (hv : Continuous v) (he : ∀ i, Differentiable ℂ (fun t => e i (v t)))
    (L : V →L[ℂ] ℂ) : Differentiable ℂ (fun t => L (v t)) := by
  intro c
  let G (w : ℂ) := (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, 1), (z - w)⁻¹ • L (v z)
  have hc : CircleIntegrable (fun z => L (v z)) c 1 :=
    (L.continuous.comp hv).continuousOn.circleIntegrable zero_le_one
  have hd : DifferentiableAt ℂ G c := by
    have ht := Complex.hasDerivAt_circleIntegral_sub_inv_smul hc (w := c) (by simp)
    exact ht.differentiableAt.const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds c zero_lt_one] with w hw
  let I := Icc (0 : ℝ) (2 * Real.pi)
  let μ : Measure I := volume.comap Subtype.val
  have : IsFiniteMeasure μ := by
    rw [isFiniteMeasure_iff, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' hs)
      _ MeasurableSet.univ, image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top
  let z (t : I) := circleMap c 1 t
  have hz : Continuous z := (continuous_circleMap c 1).comp continuous_subtype_val
  have hn (t) : z t - w ≠ 0 := sub_ne_zero.mpr fun h => (mem_ball.mp hw).ne (by
    rw [← h]; exact mem_sphere.mp (circleMap_mem_sphere c zero_le_one t))
  let k (t : I) := deriv (circleMap c 1) t • ((z t - w)⁻¹ • v (z t))
  have hk : Continuous k := by
    simp only [k,deriv_circleMap]
    exact (((continuous_circleMap 0 1).comp continuous_subtype_val).mul continuous_const).smul
      (((hz.sub continuous_const).inv₀ hn).smul (hv.comp hz))
  obtain ⟨a,ha⟩ := exists_hasWeakIntegral_of_continuous_hasCompactSupport (μ := μ) hk
    (HasCompactSupport.of_compactSpace _)
  let b := (2 * Real.pi * Complex.I : ℂ)⁻¹ • a
  have hb (P : V →L[ℂ] ℂ) : P b = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ z in C(c, 1), (z - w)⁻¹ • P (v z) := by
    unfold b
    rw [map_smul,ha.apply,circleIntegral_def_Icc,← integral_subtype_comap measurableSet_Icc]
    simp only [k,map_smul,z,μ,I]
  have hb' : b = v w := by
    refine hsep _ _ fun i => ?_
    rw [hb]
    exact ((he i).differentiableOn.diffContOnCl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
  exact (congrArg L hb'.symm).trans (hb L)

private theorem weak_entire (n : ℕ) {f : (Fin n → ℂ) → ℂ}
    (h : ∀ a : ℂ → (Fin n → ℂ), Differentiable ℂ a → Differentiable ℂ (f ∘ a)) :
    Differentiable ℂ f := by
  induction n with
  | zero =>
    have he : f = fun _ => f 0 := funext fun _ => congrArg f (Subsingleton.elim _ _)
    rw [he]
    exact differentiable_const _
  | succ n ih =>
    let e : (ℂ × (Fin n → ℂ)) ≃L[ℂ] (Fin (n+1) → ℂ) :=
      (Fin.consLinearEquiv ℂ (fun _ : Fin (n+1) => ℂ)).toContinuousLinearEquiv
    have h₁ (w : Fin n → ℂ) (_ : w ∈ univ) : DifferentiableOn ℂ (fun z => f (e (z,w))) univ :=
      (h _ (e.differentiable.comp (differentiable_id.prodMk (differentiable_const w)))).differentiableOn
    have h₂ (z : ℂ) (_ : z ∈ univ) : DifferentiableOn ℂ (fun w => f (e (z,w))) univ := by
      apply Differentiable.differentiableOn
      apply ih
      intro a ha
      exact h _ (e.differentiable.comp ((differentiable_const z).prodMk ha))
    have hd : Differentiable ℂ (f ∘ e) := by
      rw [← differentiableOn_univ, ← univ_prod_univ]
      exact SeveralComplex.differentiableOn_prod_of_separately isOpen_univ isOpen_univ h₁ h₂
    simpa [Function.comp_def] using hd.comp e.symm.differentiable

omit [FiniteDimensional ℂ E] in
private theorem bounded_off_den {d b f : E → ℂ} {W : Set E} (hw : IsOpen W)
    (hd : DifferentiableOn ℂ d W) (hb : DifferentiableOn ℂ b W)
    (he : ∀ z ∈ U ∩ W, d z * f z = b z) {y : E} (hy : y ∈ W) (hn : d y ≠ 0) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝[U] y, ‖f z‖ ≤ M := by
  have hd' := (hd.differentiableAt (hw.mem_nhds hy)).continuousAt
  have hc := (hb.differentiableAt (hw.mem_nhds hy)).continuousAt.div hd' hn
  refine ⟨‖b y / d y‖ + 1, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [hw.mem_nhds hy, hd'.eventually_ne hn,
    hc.norm.eventually_lt continuousAt_const (lt_add_one _)] with z hz hdz hlt hzu
  change ‖b z / d z‖ < _ at hlt
  rw [← he z ⟨hzu,hz⟩, mul_div_cancel_left₀ _ hdz] at hlt
  exact hlt.le

open SeveralComplex in
/-- A scalar identity on a patch extends to the common regular domain when the
argument of the linear forms varies continuously and is entire on separating tests. -/
theorem eqOn_of_meromorphic_forms {n : ℕ} {U O : Set (Fin n → ℂ)}
    {T : (Fin n → ℂ) → V →L[ℂ] ℂ} {f : (Fin n → ℂ) → ℂ}
    (hT : ∀ a, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun z => T z a) U)
    (hf : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f U)
    {ι : Type*} (e : ι → V →L[ℂ] ℂ) (hsep : ∀ a b, (∀ i, e i a = e i b) → a = b)
    {v : (Fin n → ℂ) → V} (hv : Continuous v) (he : ∀ i, Differentiable ℂ (fun z => e i (v z)))
    (ho : IsOpen O) (hne : O.Nonempty) (heq : EqOn (fun z => T z (v z)) f (O ∩ U)) :
    EqOn (fun z => T z (v z)) f U := by
  have hweak (L : V →L[ℂ] ℂ) : Differentiable ℂ (fun z => L (v z)) := by
    apply weak_entire
    intro a ha
    exact weak_curve e hsep _ (hv.comp ha.continuous) (fun i => (he i).comp ha) L
  let S := interior {z | z ∈ U → T z (v z) = f z}
  have heS : EqOn (fun z => T z (v z)) f (S ∩ U) := fun z hz => interior_subset hz.1 hz.2
  have hOS : O ⊆ S := ho.subset_interior_iff.mpr fun z hz hu => heq ⟨hz,hu⟩
  obtain ⟨a,ha⟩ := exists_bound_test T U
  have hcl : IsOpen (closure S) := by
    apply isOpen_closure_of_boundary_denominators isOpen_interior
    intro x
    obtain ⟨W,hW,hWc,hx,d,b,hd,hdn,hb,he'⟩ := (isMeromorphicOn_iff.mp (hT a)).2.2.2 x
    obtain ⟨Q,hQ,hQc,hxq,p,q,hp,hpn,hq,heq'⟩ := (isMeromorphicOn_iff.mp hf).2.2.2 x
    obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp (hW.inter hQ) x ⟨hx,hxq⟩
    have hB₁ := hB.trans inter_subset_left
    have hB₂ := hB.trans inter_subset_right
    have hBne : (ball x r).Nonempty := nonempty_ball.mpr hr
    refine ⟨ball x r,isOpen_ball,⟨hBne,(convex_ball x r).isPreconnected⟩,mem_ball_self hr,
      d*p,(hd.mono hB₁).mul (hp.mono hB₂),exists_mul_ne_zero_of_isOpen_subset hd hW hWc.2 hdn
        hp hQ hQc.2 hpn isOpen_ball hB₁ hB₂ hBne, ?_⟩
    intro y hy hn hys
    have hop := ((hd.mono hB₁).mul (hp.mono hB₂)).continuousOn.isOpen_inter_preimage
      isOpen_ball (isOpen_compl_singleton (x := 0))
    obtain ⟨t,ht,htB⟩ := Metric.isOpen_iff.mp hop y ⟨hy,hn⟩
    have hne' (z) (hz : z ∈ ball y t) : d z ≠ 0 ∧ p z ≠ 0 :=
      mul_ne_zero_iff.mp (htB hz).2
    obtain ⟨L,hL,hLd⟩ := extend_forms hT isOpen_ball (B := ball y t) fun z hz =>
      ha z (bounded_off_den hW hd hb he' (hB₁ (htB hz).1) (hne' z hz).1)
    have hF : DifferentiableOn ℂ (fun z => L z (v z)) (ball y t) :=
      differentiableOn_diag_of_separately (G := fun z w => L z (v w)) isOpen_ball
        (fun w _ => hLd (v w)) (fun z _ => (hweak (L z)).differentiableOn)
    have hQ' : ball y t ⊆ Q := fun z hz => hB₂ (htB hz).1
    have hG : DifferentiableOn ℂ (fun z => q z / p z) (ball y t) := by
      simp only [div_eq_mul_inv]
      exact (hq.mono hQ').mul ((hp.mono hQ').inv (fun z hz => (hne' z hz).2))
    have heG (z) (hz : z ∈ ball y t) (hu : z ∈ U) : q z / p z = f z := by
      rw [← heq' z ⟨hu,hQ' hz⟩, mul_div_cancel_left₀ _ (hne' z hz).2]
    obtain ⟨z,hz,hzs⟩ := _root_.mem_closure_iff.mp hys _ isOpen_ball (mem_ball_self ht)
    obtain ⟨w,⟨hw,hws⟩,hwu⟩ := hf.2.1.inter_open_nonempty (ball y t ∩ S)
      (isOpen_ball.inter isOpen_interior) ⟨z,hz,hzs⟩
    have hEq := eqOn_of_isPreconnected_of_eventuallyEq hF hG isOpen_ball
      (convex_ball y t).isPreconnected hw (by
        filter_upwards [isOpen_ball.mem_nhds hw, isOpen_interior.mem_nhds hws,
          hf.1.mem_nhds hwu] with z hz hzS hu
        rw [hL ⟨hz,hu⟩, heG z hz hu]
        exact heS ⟨hzS,hu⟩)
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [ball_mem_nhds y ht] with z hz hu
    rw [← hL ⟨hz,hu⟩, ← heG z hz hu]
    exact hEq hz
  have huniv : closure S = univ := IsClopen.eq_univ ⟨isClosed_closure,hcl⟩
    (hne.mono (hOS.trans subset_closure))
  have hD := differentiableOn_diag_of_separately (G := fun z w => T z (v w)) hf.1
    (fun w _ => (isMeromorphicOn_iff.mp (hT (v w))).2.2.1) (fun z _ => (hweak (T z)).differentiableOn)
  exact heS.of_subset_closure hD.continuousOn (isMeromorphicOn_iff.mp hf).2.2.1.continuousOn
    inter_subset_right (by simpa only [inter_comm] using (dense_iff_closure_eq.mpr huniv).open_subset_closure_inter hf.1)

end Langlands.Analysis.Meromorphic
