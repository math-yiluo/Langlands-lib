import Langlands.Geometry.Ehresmann.LocalFlow
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Flows of parametrized vector fields given in charts -/

noncomputable section

open Set Metric Topology Filter Function
open scoped NNReal

namespace Langlands.Geometry.Ehresmann

/-- A closed interval is covered by a set `S` containing one of its points, if `S` is relatively
closed in the interval and a relative neighbourhood of each of its points in the interval. -/
theorem Icc_subset_of_isClosed_of_mem_nhdsWithin {a b t₀ : ℝ} {S : Set ℝ}
    (ht₀ : t₀ ∈ Icc a b) (h₀ : t₀ ∈ S) (hcl : IsClosed (Icc a b ∩ S))
    (hop : ∀ t ∈ Icc a b ∩ S, S ∈ 𝓝[Icc a b] t) : Icc a b ⊆ S := by
  have : ConnectedSpace (Icc a b) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc (ht₀.1.trans ht₀.2))
  set T : Set (Icc a b) := {t | (t : ℝ) ∈ S} with hT
  have hTcl : IsClosed T := by
    have : T = (↑) ⁻¹' (Icc a b ∩ S) := by
      ext t
      simp [hT]
    rw [this]
    exact hcl.preimage continuous_subtype_val
  have hTop : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    rw [nhds_subtype_eq_comap]
    obtain ⟨U, hU, hUS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hop t ⟨t.2, ht⟩)
    exact ⟨U, hU, fun y hy ↦ hUS ⟨hy, y.2⟩⟩
  have hTu := IsClopen.eq_univ ⟨hTcl, hTop⟩ ⟨⟨t₀, ht₀⟩, h₀⟩
  intro t ht
  have : (⟨t, ht⟩ : Icc a b) ∈ T := by rw [hTu]; trivial
  exact this

/-- A parametrized vector field on a space `M`, given in charts. On the open set `domain` the
field is described in each chart `φ` of `atlas` by the map `field φ : H × P → H`, whose second
argument is the parameter. It is `C¹` jointly in the point and the parameter, and the local
descriptions are related by the derivatives of the transition maps. -/
structure ChartVectorField (M : Type*) [TopologicalSpace M] (H P : Type*)
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P] where
  /-- The charts in which the field is described. -/
  atlas : Set (OpenPartialHomeomorph M H)
  /-- The open set on which the field is defined. -/
  domain : Set M
  /-- The local description of the field in a chart, as a function of point and parameter. -/
  field : OpenPartialHomeomorph M H → H × P → H
  isOpen_domain : IsOpen domain
  exists_mem_atlas : ∀ x ∈ domain, ∃ φ ∈ atlas, x ∈ φ.source
  contDiffAt : ∀ φ ∈ atlas, ∀ x ∈ domain, x ∈ φ.source → ∀ v : P,
    ContDiffAt ℝ 1 (field φ) (φ x, v)
  compat : ∀ φ ∈ atlas, ∀ ψ ∈ atlas, ∀ x ∈ domain, x ∈ φ.source → x ∈ ψ.source → ∀ v : P,
    ∃ T : H →L[ℝ] H, HasFDerivAt (ψ ∘ φ.symm) T (φ x) ∧ T (field φ (φ x, v)) = field ψ (ψ x, v)

namespace ChartVectorField

variable {M : Type*} [TopologicalSpace M] {H P : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] (V : ChartVectorField M H P)

/-- `γ` is an integral curve of the field with parameter `v` on `[a, b]`: it is continuous, stays
in the domain, and in every chart of the atlas its local expression has the field as derivative
(one-sided at the end points). -/
def IsIntegralCurveOn (v : P) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ContinuousOn γ (Icc a b) ∧ ∀ t ∈ Icc a b, γ t ∈ V.domain ∧
    ∀ φ ∈ V.atlas, γ t ∈ φ.source →
      HasDerivWithinAt (φ ∘ γ) (V.field φ (φ (γ t), v)) (Icc a b) t

variable {V}

theorem hasDerivWithinAt_chart_change {v : P} {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    {φ ψ : OpenPartialHomeomorph M H} (hφA : φ ∈ V.atlas) (hψA : ψ ∈ V.atlas)
    (hγ : ContinuousWithinAt γ s t) (hdom : γ t ∈ V.domain) (hφ : γ t ∈ φ.source)
    (hψ : γ t ∈ ψ.source) (h : HasDerivWithinAt (φ ∘ γ) (V.field φ (φ (γ t), v)) s t) :
    HasDerivWithinAt (ψ ∘ γ) (V.field ψ (ψ (γ t), v)) s t := by
  obtain ⟨T, hT, hTv⟩ := V.compat φ hφA ψ hψA (γ t) hdom hφ hψ v
  have h1 := hT.comp_hasDerivWithinAt t h
  rw [hTv] at h1
  apply h1.congr_of_eventuallyEq
  · filter_upwards [hγ.eventually_mem (φ.open_source.mem_nhds hφ)] with t' ht'
    simp [φ.left_inv ht']
  · simp [φ.left_inv hφ]

/-- An integral curve may be certified by a single chart at each time. -/
theorem isIntegralCurveOn_of_exists {v : P} {γ : ℝ → M} {a b : ℝ}
    (hc : ContinuousOn γ (Icc a b))
    (h : ∀ t ∈ Icc a b, γ t ∈ V.domain ∧ ∃ φ ∈ V.atlas, γ t ∈ φ.source ∧
      HasDerivWithinAt (φ ∘ γ) (V.field φ (φ (γ t), v)) (Icc a b) t) :
    V.IsIntegralCurveOn v γ a b :=
  ⟨hc, fun t ht ↦ ⟨(h t ht).1, fun ψ hψA hψ ↦ by
    obtain ⟨hdom, φ, hφA, hφ, hd⟩ := h t ht
    exact hasDerivWithinAt_chart_change hφA hψA (hc t ht) hdom hφ hψ hd⟩⟩

theorem IsIntegralCurveOn.mono {v : P} {γ : ℝ → M} {a b c d : ℝ}
    (h : V.IsIntegralCurveOn v γ a b) (hca : a ≤ c) (hdb : d ≤ b) :
    V.IsIntegralCurveOn v γ c d := by
  have hs : Icc c d ⊆ Icc a b := Icc_subset_Icc hca hdb
  exact ⟨h.1.mono hs, fun t ht ↦ ⟨(h.2 t (hs ht)).1, fun φ hφA hφ ↦
    ((h.2 t (hs ht)).2 φ hφA hφ).mono hs⟩⟩

/-- Reversing time in an integral curve of the parameter `v` gives an integral curve of a
parameter `w` whose field is the negative one. -/
theorem IsIntegralCurveOn.comp_sub {v w : P}
    (hvw : ∀ φ ∈ V.atlas, ∀ z, V.field φ (z, w) = -V.field φ (z, v)) {γ : ℝ → M} {a b : ℝ}
    (c : ℝ) (h : V.IsIntegralCurveOn v γ a b) :
    V.IsIntegralCurveOn w (fun s ↦ γ (c - s)) (c - b) (c - a) := by
  have hmaps : MapsTo (fun s : ℝ ↦ c - s) (Icc (c - b) (c - a)) (Icc a b) := by
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨h.1.comp (continuousOn_const.sub continuousOn_id) hmaps, fun s hs ↦
    ⟨(h.2 _ (hmaps hs)).1, fun φ hφA hφ ↦ ?_⟩⟩
  have hd := (h.2 _ (hmaps hs)).2 φ hφA hφ
  have hl : HasDerivWithinAt (fun s : ℝ ↦ c - s) (-1) (Icc (c - b) (c - a)) s := by
    simpa using ((hasDerivAt_id s).const_sub c).hasDerivWithinAt
  have := hd.scomp s hl hmaps
  rw [hvw φ hφA]
  simpa [Function.comp_def] using this

/-- Uniqueness of integral curves on a closed interval. -/
theorem IsIntegralCurveOn.eqOn [T2Space M] {v : P} {γ₁ γ₂ : ℝ → M} {a b t₀ : ℝ}
    (h₁ : V.IsIntegralCurveOn v γ₁ a b) (h₂ : V.IsIntegralCurveOn v γ₂ a b)
    (ht₀ : t₀ ∈ Icc a b) (heq : γ₁ t₀ = γ₂ t₀) : EqOn γ₁ γ₂ (Icc a b) := by
  apply Icc_subset_of_isClosed_of_mem_nhdsWithin ht₀ heq
  · exact (h₁.1.prodMk h₂.1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
  · rintro t ⟨ht, hteq⟩
    have hdom := (h₁.2 t ht).1
    obtain ⟨φ, hφA, hφ⟩ := V.exists_mem_atlas _ hdom
    obtain ⟨K, s, hs, hK⟩ := exists_lipschitzOnWith_slice (V.contDiffAt φ hφA _ hdom hφ v)
    have hN : φ.source ∩ φ ⁻¹' s ∈ 𝓝 (γ₁ t) :=
      inter_mem (φ.open_source.mem_nhds hφ) ((φ.continuousAt hφ).preimage_mem_nhds hs)
    have hN₂ : φ.source ∩ φ ⁻¹' s ∈ 𝓝 (γ₂ t) := by rwa [← hteq]
    have e₁ := (h₁.1 t ht).eventually_mem hN
    have e₂ := (h₂.1 t ht).eventually_mem hN₂
    have hself : ∀ᶠ t' in 𝓝[Icc a b] t, t' ∈ Icc a b := self_mem_nhdsWithin
    have hfg : ∀ᶠ t' in 𝓝[Icc a b] t, (φ ∘ γ₁) t' = (φ ∘ γ₂) t' := by
      refine eventuallyEq_of_lipschitzOnWith ht hK ?_ ?_
        (by simp only [Function.comp_apply]; rw [show γ₁ t = γ₂ t from hteq])
      · filter_upwards [e₁, hself] with t' h1 h2
        exact ⟨(h₁.2 t' h2).2 φ hφA h1.1, h1.2⟩
      · filter_upwards [e₂, hself] with t' h1 h2
        exact ⟨(h₂.2 t' h2).2 φ hφA h1.1, h1.2⟩
    filter_upwards [hfg, e₁, e₂] with t' h h1 h2
    exact φ.injOn h1.1 h2.1 h

/-- A local flow box: a chart of the atlas together with a local flow of the field in that
chart, defined for initial data in a closed ball and times in `[-ε, ε]`. -/
structure FlowBox (V : ChartVectorField M H P) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph M H
  mem_atlas : chart ∈ V.atlas
  /-- The centre, a point of the chart's target and a parameter. -/
  center : H × P
  /-- The time bound. -/
  ε : ℝ
  /-- The radius of the ball of initial data. -/
  r : ℝ
  ε_pos : 0 < ε
  /-- The local flow in the chart. -/
  α : H × P → ℝ → H
  spec : ∀ q ∈ closedBall center r, α q 0 = q.1 ∧ ∀ t ∈ Icc (-ε) ε,
    α q t ∈ chart.target ∩ chart.symm ⁻¹' V.domain ∧
      HasDerivWithinAt (α q) (V.field chart (α q t, q.2)) (Icc (-ε) ε) t
  cont : ContinuousOn (uncurry α) (closedBall center r ×ˢ Icc (-ε) ε)

namespace FlowBox

variable (B : FlowBox V)

/-- The initial data (point and parameter) handled by a flow box. -/
def set : Set (M × P) :=
  (B.chart.source ×ˢ univ) ∩ (fun p : M × P ↦ (B.chart p.1, p.2)) ⁻¹' ball B.center B.r

/-- The curve of a flow box through the initial data `p`. -/
def curve (p : M × P) (t : ℝ) : M := B.chart.symm (B.α (B.chart p.1, p.2) t)

theorem isOpen_set : IsOpen B.set := by
  apply ContinuousOn.isOpen_inter_preimage _ (B.chart.open_source.prod isOpen_univ) isOpen_ball
  exact (B.chart.continuousOn.comp continuousOn_fst (fun p hp ↦ hp.1)).prodMk continuousOn_snd

theorem curve_zero {p : M × P} (hp : p ∈ B.set) : B.curve p 0 = p.1 := by
  have hq := (B.spec _ (ball_subset_closedBall hp.2)).1
  simp only [curve, hq]
  exact B.chart.left_inv hp.1.1

theorem isIntegralCurveOn {p : M × P} (hp : p ∈ B.set) {ε' : ℝ} (hε' : ε' ≤ B.ε) :
    V.IsIntegralCurveOn p.2 (B.curve p) (-ε') ε' := by
  have hq := B.spec _ (ball_subset_closedBall hp.2)
  have hsub : Icc (-ε') ε' ⊆ Icc (-B.ε) B.ε := Icc_subset_Icc (by linarith) hε'
  have hαc : ContinuousOn (B.α (B.chart p.1, p.2)) (Icc (-B.ε) B.ε) :=
    HasDerivWithinAt.continuousOn fun t ht ↦ (hq.2 t ht).2
  have hcont : ContinuousOn (B.curve p) (Icc (-ε') ε') :=
    B.chart.continuousOn_symm.comp (hαc.mono hsub) fun t ht ↦ (hq.2 t (hsub ht)).1.1
  refine isIntegralCurveOn_of_exists hcont fun t ht ↦ ?_
  have hmem := (hq.2 t (hsub ht)).1
  refine ⟨hmem.2, B.chart, B.mem_atlas, B.chart.map_target hmem.1, ?_⟩
  have hd := ((hq.2 t (hsub ht)).2).mono hsub
  have heq : EqOn (B.chart ∘ B.curve p) (B.α (B.chart p.1, p.2)) (Icc (-ε') ε') :=
    fun t' ht' ↦ B.chart.right_inv (hq.2 t' (hsub ht')).1.1
  rw [show B.chart (B.curve p t) = B.α (B.chart p.1, p.2) t from heq ht]
  exact hd.congr heq (heq ht)

end FlowBox

theorem exists_flowBox [CompleteSpace H] [CompleteSpace P] {x : M} (hx : x ∈ V.domain)
    (v : P) : ∃ B : FlowBox V, (x, v) ∈ B.set := by
  obtain ⟨φ, hφA, hφ⟩ := V.exists_mem_atlas x hx
  have hU : φ.target ∩ φ.symm ⁻¹' V.domain ∈ 𝓝 (φ x, v).1 := by
    apply (φ.isOpen_inter_preimage_symm V.isOpen_domain).mem_nhds
    exact ⟨φ.map_source hφ, by simpa [φ.left_inv hφ] using hx⟩
  obtain ⟨ε, hε, r, hr, α, hα, hαc⟩ := exists_local_flow hU (V.contDiffAt φ hφA x hx hφ v)
  refine ⟨⟨φ, hφA, (φ x, v), ε, r, hε, α, hα, hαc⟩, ⟨hφ, mem_univ _⟩, ?_⟩
  simp [hr]

theorem exists_pos_forall_le_of_finset {ι : Type*} (T : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ T, 0 < f i) : ∃ ε > (0 : ℝ), ∀ i ∈ T, ε ≤ f i := by
  rcases T.eq_empty_or_nonempty with hT | hT
  · exact ⟨1, one_pos, by simp [hT]⟩
  · obtain ⟨i₀, hi₀, hmin⟩ := T.exists_min_image f hT
    exact ⟨f i₀, hf i₀ hi₀, hmin⟩

/-- **Flows over compact sets.** For a compact set `K` in the domain and a compact set `C` of
parameters there is a uniform time `ε > 0` and a flow `Fl v x t`, defined for `x ∈ K`, `v ∈ C`
and `t ∈ [-ε, ε]`, whose curves are integral curves starting at `x`, jointly continuous in all
variables. -/
theorem exists_flow [T2Space M] [CompleteSpace H] [CompleteSpace P] {K : Set M} (hK : IsCompact K)
    (hKW : K ⊆ V.domain) {C : Set P} (hC : IsCompact C) :
    ∃ ε > (0 : ℝ), ∃ Fl : P → M → ℝ → M,
      (∀ x ∈ K, ∀ v ∈ C, Fl v x 0 = x ∧ V.IsIntegralCurveOn v (Fl v x) (-ε) ε) ∧
      ContinuousOn (fun p : (M × P) × ℝ ↦ Fl p.1.2 p.1.1 p.2) ((K ×ˢ C) ×ˢ Icc (-ε) ε) := by
  classical
  obtain ⟨T, hT⟩ := (hK.prod hC).elim_finite_subcover (fun B : FlowBox V ↦ B.set)
    (fun B ↦ B.isOpen_set) (fun p hp ↦ by
      obtain ⟨B, hB⟩ := exists_flowBox (hKW hp.1) p.2
      exact mem_iUnion.2 ⟨B, hB⟩)
  obtain ⟨ε, hε, hεle⟩ := exists_pos_forall_le_of_finset T (fun B ↦ B.ε) (fun B _ ↦ B.ε_pos)
  set Fl : P → M → ℝ → M := fun v x t ↦
    if h : ∃ B ∈ T, (x, v) ∈ B.set then (h.choose).curve (x, v) t else x with hFl
  have hagree : ∀ x v, ∀ B ∈ T, (x, v) ∈ B.set → ∀ t ∈ Icc (-ε) ε,
      Fl v x t = B.curve (x, v) t := by
    intro x v B hB hxB t ht
    have h : ∃ B ∈ T, (x, v) ∈ B.set := ⟨B, hB, hxB⟩
    have hFlx : Fl v x t = (h.choose).curve (x, v) t := by
      simp only [hFl]
      rw [dite_eq_left h]
    rw [hFlx]
    have h0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, by linarith⟩
    refine IsIntegralCurveOn.eqOn
      ((h.choose).isIntegralCurveOn h.choose_spec.2 (hεle _ h.choose_spec.1))
      (B.isIntegralCurveOn hxB (hεle B hB)) h0 ?_ ht
    rw [FlowBox.curve_zero _ h.choose_spec.2, FlowBox.curve_zero _ hxB]
  have hcover : ∀ x ∈ K, ∀ v ∈ C, ∃ B ∈ T, (x, v) ∈ B.set := by
    intro x hx v hv
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 (hT (show (x, v) ∈ K ×ˢ C from ⟨hx, hv⟩))
    exact ⟨B, hB, hxB⟩
  refine ⟨ε, hε, Fl, fun x hx v hv ↦ ?_, ?_⟩
  · obtain ⟨B, hB, hxB⟩ := hcover x hx v hv
    have hI := B.isIntegralCurveOn hxB (hεle B hB)
    have heq : EqOn (Fl v x) (B.curve (x, v)) (Icc (-ε) ε) := fun t ht ↦ hagree x v B hB hxB t ht
    refine ⟨?_, ?_⟩
    · rw [heq ⟨by linarith, by linarith⟩, FlowBox.curve_zero _ hxB]
    · refine ⟨hI.1.congr heq, fun t ht ↦ ⟨by rw [heq ht]; exact (hI.2 t ht).1,
        fun φ hφA hφ ↦ ?_⟩⟩
      rw [heq ht] at hφ ⊢
      exact ((hI.2 t ht).2 φ hφA hφ).congr (fun t' ht' ↦ by simp [heq ht'])
        (by simp [heq ht])
  · apply continuousOn_of_locally_continuousOn
    rintro ⟨⟨x, v⟩, t⟩ ⟨⟨hx, hv⟩, ht⟩
    obtain ⟨B, hB, hxB⟩ := hcover x hx v hv
    refine ⟨B.set ×ˢ univ, B.isOpen_set.prod isOpen_univ, ⟨hxB, mem_univ _⟩, ?_⟩
    have hform : ContinuousOn (fun p : (M × P) × ℝ ↦ B.curve p.1 p.2)
        (B.set ×ˢ Icc (-ε) ε) := by
      have hmap : ContinuousOn (fun p : (M × P) × ℝ ↦ ((B.chart p.1.1, p.1.2), p.2))
          (B.set ×ˢ Icc (-ε) ε) := by
        refine ((B.chart.continuousOn.comp (continuous_fst.comp continuous_fst).continuousOn
          fun p hp ↦ hp.1.1.1).prodMk (continuous_snd.comp continuous_fst).continuousOn).prodMk
          continuous_snd.continuousOn
      have hmaps : MapsTo (fun p : (M × P) × ℝ ↦ ((B.chart p.1.1, p.1.2), p.2))
          (B.set ×ˢ Icc (-ε) ε) (closedBall B.center B.r ×ˢ Icc (-B.ε) B.ε) := by
        intro p hp
        exact ⟨ball_subset_closedBall hp.1.2,
          Icc_subset_Icc (by linarith [hεle B hB]) (hεle B hB) hp.2⟩
      have h2 := B.cont.comp hmap hmaps
      refine B.chart.continuousOn_symm.comp h2 ?_
      intro p hp
      have := (B.spec _ (ball_subset_closedBall hp.1.2)).2 p.2
        (Icc_subset_Icc (by linarith [hεle B hB]) (hεle B hB) hp.2)
      exact this.1.1
    refine (hform.mono ?_).congr ?_
    · intro p hp
      exact ⟨hp.2.1, hp.1.2⟩
    · intro p hp
      exact hagree p.1.1 p.1.2 B hB hp.2.1 p.2 hp.1.2

end ChartVectorField

end Langlands.Geometry.Ehresmann
