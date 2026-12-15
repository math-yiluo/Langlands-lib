import Langlands.Covering.KazhdanPatterson.KPResidueContinuation

/-! # Local bounds off analytic zero sets for varying vectors -/

noncomputable section
open Filter Metric Set TopologicalSpace
open scoped Manifold Topology
set_option autoImplicit false
namespace Langlands.Analysis.Meromorphic

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y]
  {x : E} {P Q : E → Prop} {U : Set E}

/-- The property holds locally outside the zeros of a nonzero holomorphic germ. -/
def OffDivisorAt (x : E) (P : E → Prop) : Prop :=
  ∃ W : Set E, IsOpen W ∧ IsConnected W ∧ x ∈ W ∧ ∃ d : E → ℂ,
    DifferentiableOn ℂ d W ∧ (∃ z ∈ W, d z ≠ 0) ∧ ∀ z ∈ W, d z ≠ 0 → P z

theorem OffDivisorAt.of_forall (h : ∀ z, P z) : OffDivisorAt x P :=
  ⟨ball x 1, isOpen_ball, (convex_ball x 1).isConnected (nonempty_ball.mpr one_pos),
    mem_ball_self one_pos, fun _ => 1, differentiableOn_const _,
    ⟨x, mem_ball_self one_pos, one_ne_zero⟩, fun z _ _ => h z⟩

theorem OffDivisorAt.mono (h : OffDivisorAt x P) (h' : ∀ z, P z → Q z) : OffDivisorAt x Q := by
  obtain ⟨W,ho,hc,hx,d,hd,hn,hp⟩ := h
  exact ⟨W,ho,hc,hx,d,hd,hn,fun z hz hne => h' z (hp z hz hne)⟩

theorem OffDivisorAt.and (h : OffDivisorAt x P) (k : OffDivisorAt x Q) :
    OffDivisorAt x (fun z => P z ∧ Q z) := by
  obtain ⟨W,ho,hc,hx,d,hd,hn,hp⟩ := h
  obtain ⟨V,vo,vc,vx,e,he,en,hq⟩ := k
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp (ho.inter vo) x ⟨hx,vx⟩
  have h₁ := hB.trans inter_subset_left
  have h₂ := hB.trans inter_subset_right
  have hne : (ball x r).Nonempty := nonempty_ball.mpr hr
  refine ⟨ball x r,isOpen_ball,(convex_ball x r).isConnected hne,mem_ball_self hr,d*e,
    (hd.mono h₁).mul (he.mono h₂),exists_mul_ne_zero_of_isOpen_subset hd ho hc.2 hn
      he vo vc.2 en isOpen_ball h₁ h₂ hne,fun z hz h => ?_⟩
  exact ⟨hp z (h₁ hz) (mul_ne_zero_iff.mp h).1,hq z (h₂ hz) (mul_ne_zero_iff.mp h).2⟩

theorem OffDivisorAt.forall_mem {ι : Type*} (t : Finset ι) {R : ι → E → Prop}
    (h : ∀ i, OffDivisorAt x (R i)) : OffDivisorAt x (fun z => ∀ i ∈ t, R i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact .of_forall (by simp)
  | insert i t _ ih =>
    refine ((h i).and ih).mono fun z hz j hj => ?_
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hz.1
    · exact hz.2 j hj

/-- A bound uniform on some neighbourhood of the spatial variable. -/
def JointBound (F : E → Y → ℂ) (U : Set E) (x : E) (y : Y) : Prop :=
  ∃ M : ℝ, ∃ G ∈ 𝓝 y, ∀ᶠ z in 𝓝[U] x, ∀ b ∈ G, ‖F z b‖ ≤ M

omit [NormedSpace ℂ E] in
theorem compact_bound {F : E → Y → ℂ} {C : Set Y} (hc : IsCompact C)
    (h : ∀ y ∈ C, JointBound F U x y) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝[U] x, ∀ b ∈ C, ‖F z b‖ ≤ M := by
  refine hc.induction_on (p := fun s => ∃ M : ℝ, ∀ᶠ z in 𝓝[U] x, ∀ b ∈ s, ‖F z b‖ ≤ M)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨M,hM⟩
    exact ⟨M,hM.mono fun _ hz b hb => hz b (hst hb)⟩
  · rintro s t ⟨M,hM⟩ ⟨N,hN⟩
    refine ⟨max M N, ?_⟩
    filter_upwards [hM,hN] with z hz hz' b hb
    exact hb.elim (fun h => le_max_of_le_left (hz b h)) (fun h => le_max_of_le_right (hz' b h))
  · intro y hy
    obtain ⟨M,G,hG,hm⟩ := h y hy
    exact ⟨G,mem_nhdsWithin_of_mem_nhds hG,M,hm⟩

theorem compact_offDivisorAt {F : E → Y → ℂ} {C : Set Y} (hc : IsCompact C)
    (h : ∀ y : Y, ∃ G ∈ 𝓝 y, OffDivisorAt x (fun z => ∀ b ∈ G, JointBound F U z b)) :
    OffDivisorAt x (fun z => ∃ M : ℝ, ∀ᶠ t in 𝓝[U] z, ∀ b ∈ C, ‖F t b‖ ≤ M) := by
  suffices hh : OffDivisorAt x (fun z => ∀ b ∈ C, JointBound F U z b) from
    hh.mono fun _ hz => compact_bound hc hz
  refine hc.induction_on (p := fun s => OffDivisorAt x (fun z => ∀ b ∈ s, JointBound F U z b))
    (.of_forall (by simp)) ?_ ?_ ?_
  · exact fun _ _ hst ht => ht.mono fun _ hz b hb => hz b (hst hb)
  · exact fun _ _ hs ht => (hs.and ht).mono fun _ hz b hb => hb.elim (hz.1 b) (hz.2 b)
  · intro y _
    obtain ⟨G,hG,hg⟩ := h y
    exact ⟨G,mem_nhdsWithin_of_mem_nhds hG,hg⟩

variable {V : Type*} [FiniteDimensional ℂ E] [AddCommGroup V] [Module ℂ V] [UniformSpace V]
  [IsUniformAddGroup V] [ContinuousSMul ℂ V] [BaireSpace V]

/-- The Baire test from `KPResidueContinuation`, keeping the neighbourhood of each vector
on which the same estimate works. -/
theorem exists_joint_bound_test (T : E → V →L[ℂ] ℂ) (U : Set E) :
    ∃ a : V, ∀ x : E, (∃ M : ℝ, ∀ᶠ z in 𝓝[U] x, ‖T z a‖ ≤ M) →
      ∀ v, JointBound (fun z b => T z b) U x v := by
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
  have hev : ∀ᶠ c : ℂ in 𝓝 0, a + c • v ∈ interior (A (j,m)) := by
    have h : Continuous (fun c : ℂ => a + c • v) := by fun_prop
    exact (h.tendsto 0).eventually_mem (by simpa using isOpen_interior.mem_nhds hai)
  obtain ⟨c,hc',hc0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
  have he : Continuous (fun b : V => a + c • b) := by fun_prop
  refine ⟨(m + (m : ℝ)) / ‖c‖, _, (he.tendsto v).eventually_mem
    (mem_interior_iff_mem_nhds.mp hc'), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hB.isOpen (mem_range_self j)).mem_nhds hj),
    self_mem_nhdsWithin] with z hz hzU b hb
  rw [le_div_iff₀' (norm_pos_iff.mpr hc0), ← norm_smul, ← map_smul,
    show c • b = a + c • b - a by abel, map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (mem_iInter.mp hb ⟨z,hz,hzU⟩)
    (mem_iInter.mp haA ⟨z,hz,hzU⟩))

omit [FiniteDimensional ℂ E] [NormedSpace ℂ E] [AddCommGroup V] [Module ℂ V] [IsUniformAddGroup V]
  [ContinuousSMul ℂ V] [BaireSpace V] in
theorem JointBound.comp {F : E → Y → ℂ} {T : E → V → ℂ} {v : E × Y → V} {y : Y}
    (h : JointBound T U x (v (x,y))) (hv : ContinuousAt v (x,y))
    (he : ∀ᶠ b in 𝓝 y, ∀ z ∈ U, F z b = T z (v (z,b))) : JointBound F U x y := by
  obtain ⟨M,G,hG,hm⟩ := h
  have hw := hv.preimage_mem_nhds hG
  rw [nhds_prod_eq] at hw
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp hw
  refine ⟨M,_,inter_mem hB he,?_⟩
  filter_upwards [hm, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hA] with z hz hu ha b hb
  rw [hb.2 z hu]
  exact hz _ (hAB (show (z,b) ∈ A ×ˢ B from ⟨ha,hb.1⟩))

omit [FiniteDimensional ℂ E] in
theorem offDivisorAt_scalar_bound {f : E → ℂ} (hf : IsMeromorphicOn 𝓘(ℂ,E) f U) (x : E) :
    OffDivisorAt x (fun y => ∃ M : ℝ, ∀ᶠ z in 𝓝[U] y, ‖f z‖ ≤ M) := by
  obtain ⟨W,hw,hc,hx,d,b,hd,hn,hb,he⟩ := (isMeromorphicOn_iff.mp hf).2.2.2 x
  refine ⟨W,hw,hc,hx,d,hd,hn,?_⟩
  intro y hy hn
  have hd' := (hd.differentiableAt (hw.mem_nhds hy)).continuousAt
  have hc' := (hb.differentiableAt (hw.mem_nhds hy)).continuousAt.div hd' hn
  refine ⟨‖b y / d y‖ + 1, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [hw.mem_nhds hy, hd'.eventually_ne hn,
    hc'.norm.eventually_lt continuousAt_const (lt_add_one _)] with z hz hdz hlt hzu
  change ‖b z / d z‖ < _ at hlt
  rw [← he z ⟨hzu,hz⟩, mul_div_cancel_left₀ _ hdz] at hlt
  exact hlt.le

open Asymptotics

/- The boundary argument of `KPResidueContinuation` localized to a connected open region. -/
omit [FiniteDimensional ℂ E] in
theorem closure_of_offDivisorAt {Ω S : Set E} (hΩ : IsPreconnected Ω)
    (hs : IsOpen S) (hne : (Ω ∩ S).Nonempty)
    (h : ∀ x ∈ Ω, OffDivisorAt x (fun y => y ∈ closure S → y ∈ S)) : Ω ⊆ closure S := by
  classical
  suffices hh : Ω ⊆ interior (closure S) from hh.trans interior_subset
  refine hΩ.subset_of_closure_inter_subset isOpen_interior ?_ ?_
  · obtain ⟨y,hy,hy'⟩ := hne
    exact ⟨y,hy,hs.subset_interior_iff.mpr subset_closure hy'⟩
  rintro x ⟨hxc,hxΩ⟩
  have hx : x ∈ closure S := closure_minimal interior_subset isClosed_closure hxc
  obtain ⟨W,hw,hwc,hxw,d,hd,hdn,hb⟩ := h x hxΩ
  rw [mem_interior_iff_mem_nhds]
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
  apply (subset_closure_inter_ne_zero hd hw hwc.2 hdn hw subset_rfl).trans
  apply closure_mono
  rintro z ⟨hz,hn⟩
  by_contra ht
  exact mul_ne_zero hn hn ((ite_eq_right ht).symm.trans (hzero hz))

/-- Local holomorphic representatives on the intersection with `U`, away from a local divisor. -/
def RegularOffDivisors (M : E → ℂ) (U : Set E) : Prop :=
  ContinuousOn M U ∧ ∀ x, OffDivisorAt x (fun y => ∃ V : Set E, IsOpen V ∧ y ∈ V ∧
    ∃ H : E → ℂ, DifferentiableOn ℂ H V ∧ EqOn H M (V ∩ U))

omit [FiniteDimensional ℂ E] in
theorem eqOn_zero_of_regularOffDivisors {ι : Type*} [Fintype ι] {Ω : Set E}
    (hΩo : IsOpen Ω) (hΩ : IsPreconnected Ω) (hUo : IsOpen U) (hUd : Dense U) {a M : ι → E → ℂ}
    (ha : ∀ i, DifferentiableOn ℂ (a i) Ω) (hM : ∀ i, RegularOffDivisors (M i) U)
    {O : Set E} (hOo : IsOpen O) (hOΩ : O ⊆ Ω) (hOne : O.Nonempty)
    (h0 : ∀ s ∈ O, s ∈ U → ∑ i, a i s * M i s = 0) :
    ∀ s ∈ Ω, s ∈ U → ∑ i, a i s * M i s = 0 := by
  classical
  let Ψ (s : E) := ∑ i, a i s * M i s
  let S : Set E := {x | ∀ᶠ y in 𝓝 x, y ∈ U → Ψ y = 0}
  have hs : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hsub : Ω ⊆ closure S := by
    refine closure_of_offDivisorAt hΩ hs ?_ ?_
    · obtain ⟨o, ho⟩ := hOne
      exact ⟨o, hOΩ ho, Filter.mem_of_superset (hOo.mem_nhds ho) (fun s ht => h0 s ht)⟩
    intro x hx
    obtain ⟨W,hW,hWc,hxW,d,hd,hdn,hp⟩ := OffDivisorAt.forall_mem Finset.univ
      (fun i => (hM i).2 x)
    obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp (hW.inter hΩo) x ⟨hxW,hx⟩
    refine ⟨ball x r,isOpen_ball,(convex_ball x r).isConnected (nonempty_ball.mpr hr),
      mem_ball_self hr,d,hd.mono (hB.trans inter_subset_left),
      exists_ne_zero_of_isOpen_subset hd hW hWc.2 hdn isOpen_ball (hB.trans inter_subset_left)
        (nonempty_ball.mpr hr),?_⟩
    intro y hy hn hyc
    choose V hv hyv H hH he using fun i => hp y (hB hy).1 hn i (Finset.mem_univ _)
    obtain ⟨t,ht,htB⟩ := Metric.isOpen_iff.mp (hΩo.inter (isOpen_iInter_of_finite hv)) y
      ⟨(hB hy).2,mem_iInter.mpr hyv⟩
    have htV (i) := htB.trans (inter_subset_right.trans (iInter_subset V i))
    let F (z : E) := ∑ i, a i z * H i z
    have hF : DifferentiableOn ℂ F (ball y t) := DifferentiableOn.fun_sum fun i _ =>
      ((ha i).mono (htB.trans inter_subset_left)).mul ((hH i).mono (htV i))
    have hEq : EqOn F Ψ (ball y t ∩ U) := fun z hz => Finset.sum_congr rfl fun i _ =>
      congrArg (a i z * ·) (he i ⟨htV i hz.1,hz.2⟩)
    obtain ⟨z,hz,hzs⟩ := _root_.mem_closure_iff.mp hyc (ball y t) isOpen_ball (mem_ball_self ht)
    have hzero : EqOn F 0 ((ball y t ∩ S) ∩ U) := by
      rintro w ⟨⟨hw,hws⟩,hu⟩
      exact (hEq ⟨hw,hu⟩).trans (Filter.Eventually.self_of_nhds hws hu)
    have hzero' := hzero.of_subset_closure (hF.continuousOn.mono inter_subset_left)
      continuousOn_const inter_subset_left (hUd.open_subset_closure_inter (isOpen_ball.inter hs))
    have hzero'' := differentiableOn_eqOn_zero_of_isPreconnected hF isOpen_ball
      (convex_ball y t).isPreconnected (isOpen_ball.inter hs) inter_subset_left ⟨z,hz,hzs⟩
      (fun _ hw => hzero' hw)
    exact Filter.mem_of_superset (ball_mem_nhds y ht) fun w hw hu =>
      (hEq ⟨hw,hu⟩).symm.trans (hzero'' hw)
  have hΨc : ContinuousOn Ψ (Ω ∩ U) := continuousOn_finsetSum _ fun i _ =>
    ((ha i).continuousOn.mono inter_subset_left).mul ((hM i).1.mono inter_subset_right)
  have heq : EqOn Ψ 0 ((Ω ∩ U) ∩ S) := fun _ h => Filter.Eventually.self_of_nhds h.2 h.1.2
  have hcl : Ω ∩ U ⊆ closure ((Ω ∩ U) ∩ S) := by
    intro z hz
    rw [_root_.mem_closure_iff]
    intro A hA hza
    obtain ⟨b,⟨hb,hb'⟩,hbs⟩ := _root_.mem_closure_iff.mp (hsub hz.1) _
      (hA.inter (hΩo.inter hUo)) ⟨hza,hz⟩
    exact ⟨b,hb,hb',hbs⟩
  exact fun _ hsΩ hsU => heq.of_subset_closure hΨc continuousOn_const inter_subset_left hcl ⟨hsΩ,hsU⟩

end Langlands.Analysis.Meromorphic
