import Langlands.Geometry.Ehresmann.FibredAtlas

/-! # Local triviality of proper maps with a fibred atlas (Ehresmann's fibration theorem) -/

noncomputable section

open Set Metric Topology Filter Function

namespace Langlands.Geometry.Ehresmann

variable {M : Type*} [TopologicalSpace M]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {π : M → E} {D : Set M} {A : Set (OpenPartialHomeomorph M (E × F))}

namespace IsFibredAtlas

/-- A map with a fibred atlas is continuous at the points of the chart sources. -/
theorem continuousAt_proj (hA : IsFibredAtlas π D A) {φ : OpenPartialHomeomorph M (E × F)}
    (hφ : φ ∈ A) {x : M} (hx : x ∈ φ.source) : ContinuousAt π x := by
  have : (fun y ↦ (φ y).1) =ᶠ[𝓝 x] π := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    exact hA.fst_eq φ hφ y hy
  exact (continuous_fst.continuousAt.comp (φ.continuousAt hx)).congr this

variable [T2Space M]

/-- Along an integral curve of the lift of the constant field `w`, the projection moves with
constant velocity `w`. -/
theorem proj_eq_of_isIntegralCurveOn (hA : IsFibredAtlas π D A) (T : Finset (ChartBump A)) {w : E} {γ : ℝ → M}
    {a b : ℝ} (hγ : (hA.liftVectorField T).IsIntegralCurveOn w γ a b) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    π (γ t) = π (γ t₀) + (t - t₀) • w := by
  set g : ℝ → E := fun s ↦ π (γ s) - s • w with hg
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt g 0 (Icc a b) s := by
    intro s hs
    have hdom := (hγ.2 s hs).1
    obtain ⟨φ, hφ, hsφ⟩ := (hA.liftVectorField T).exists_mem_atlas _ hdom
    have h1 := (hγ.2 s hs).2 φ hφ hsφ
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := F)).comp_hasDerivWithinAt s h1
    have hfst : (liftField T φ (φ (γ s), w)).1 = w :=
      hA.liftField_fst T hφ hsφ (show 0 < bumpSum T (γ s) from hdom).ne' w
    have hev : (fun s' ↦ π (γ s')) =ᶠ[𝓝[Icc a b] s] Prod.fst ∘ (φ ∘ γ) := by
      filter_upwards [(hγ.1 s hs).eventually_mem (φ.open_source.mem_nhds hsφ)] with s' hs'
      exact (hA.fst_eq φ hφ _ hs').symm
    have h3 : HasDerivWithinAt (fun s' ↦ π (γ s')) w (Icc a b) s := by
      refine HasDerivWithinAt.congr_of_eventuallyEq ?_ hev (hA.fst_eq φ hφ _ hsφ).symm
      convert h2 using 1
      exact hfst.symm
    have h4 := h3.sub ((hasDerivWithinAt_id s (Icc a b)).smul_const w)
    simp only [id_eq, one_smul, sub_self] at h4
    exact h4
  have hconst := constant_of_has_deriv_right_zero (f := g) (a := a) (b := b)
    (fun s hs ↦ (hd s hs).continuousWithinAt)
    (fun s hs ↦ (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
  have hgt : g t = g t₀ := (hconst t ht).trans (hconst t₀ ht₀).symm
  simp only [hg] at hgt
  calc π (γ t) = (π (γ t) - t • w) + t • w := (sub_add_cancel _ _).symm
    _ = (π (γ t₀) - t₀ • w) + t • w := by rw [hgt]
    _ = π (γ t₀) + (t - t₀) • w := by rw [sub_smul]; abel

/-- An integral curve of the lift of a constant field that meets the closed set `D` stays
in `D`. -/
theorem mem_of_isIntegralCurveOn (hA : IsFibredAtlas π D A) (hD : IsClosed D)
    (T : Finset (ChartBump A)) {w : E} {γ : ℝ → M}
    {a b : ℝ} (hγ : (hA.liftVectorField T).IsIntegralCurveOn w γ a b) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (h₀ : γ t₀ ∈ D) {t : ℝ} (ht : t ∈ Icc a b) : γ t ∈ D := by
  refine Icc_subset_of_isClosed_of_mem_nhdsWithin (S := {s | γ s ∈ D}) ht₀ h₀
    (hγ.1.preimage_isClosed_of_isClosed isClosed_Icc hD) ?_ ht
  rintro s ⟨hs, hsD⟩
  have hdom := (hγ.2 s hs).1
  obtain ⟨φ, hφ, hsφ⟩ := (hA.liftVectorField T).exists_mem_atlas _ hdom
  have hφD : ∀ y ∈ φ.source, y ∈ D ↔ (φ y).2 = 0 :=
    (hA.adapted φ hφ).resolve_left fun h ↦ h _ hsφ hsD
  have hz₀2 : (φ (γ s)).2 = 0 := (hφD _ hsφ).1 hsD
  have hz₀t : φ (γ s) ∈ φ.target := φ.map_source hsφ
  obtain ⟨K, U, hU, hK⟩ := exists_lipschitzOnWith_slice
    ((hA.liftVectorField T).contDiffAt φ hφ _ hdom hsφ w)
  set ℓ : ℝ → E × F := fun s' ↦ ((φ (γ s)).1 + (s' - s) • w, 0) with hℓ
  have hℓs : ℓ s = φ (γ s) := by
    ext
    · simp [hℓ]
    · simp [hℓ, hz₀2]
  have hℓd : ∀ s', HasDerivAt ℓ ((w, 0) : E × F) s' := by
    intro s'
    have h1 : HasDerivAt (fun s' : ℝ ↦ (φ (γ s)).1 + (s' - s) • w) w s' := by
      have := (((hasDerivAt_id s').sub_const s).smul_const w).const_add (φ (γ s)).1
      simpa using this
    exact h1.prodMk (hasDerivAt_const s' (0 : F))
  have hℓc : Continuous ℓ := continuous_iff_continuousAt.2 fun s' ↦ (hℓd s').continuousAt
  have hW : φ.target ∩ φ.symm ⁻¹' {x | 0 < bumpSum T x} ∈ 𝓝 (ℓ s) := by
    rw [hℓs]
    refine inter_mem (φ.open_target.mem_nhds hz₀t)
      ((φ.continuousAt_symm hz₀t).preimage_mem_nhds ?_)
    rw [φ.left_inv hsφ]
    exact (hA.liftVectorField T).isOpen_domain.mem_nhds hdom
  have hU' : U ∈ 𝓝 (ℓ s) := by rw [hℓs]; exact hU
  have hev_g : ∀ᶠ s' in 𝓝[Icc a b] s,
      HasDerivWithinAt ℓ (liftField T φ (ℓ s', w)) (Icc a b) s' ∧ ℓ s' ∈ U := by
    filter_upwards [hℓc.continuousWithinAt.eventually_mem hU',
      hℓc.continuousWithinAt.eventually_mem hW] with s' h1 h2
    refine ⟨?_, h1⟩
    have hy : φ.symm (ℓ s') ∈ φ.source := φ.map_target h2.1
    have hyφ : φ (φ.symm (ℓ s')) = ℓ s' := φ.right_inv h2.1
    have hyD : φ.symm (ℓ s') ∈ D := (hφD _ hy).2 (by rw [hyφ])
    have hpos : bumpSum T (φ.symm (ℓ s')) ≠ 0 := (show 0 < bumpSum T _ from h2.2).ne'
    have hval : liftField T φ (ℓ s', w) = (w, 0) := by
      rw [← hyφ]
      ext
      · exact hA.liftField_fst T hφ hy hpos w
      · exact hA.liftField_snd_of_mem T hφ hy hyD w
    rw [hval]
    exact (hℓd s').hasDerivWithinAt
  have hN : φ.source ∩ φ ⁻¹' U ∈ 𝓝 (γ s) :=
    inter_mem (φ.open_source.mem_nhds hsφ) ((φ.continuousAt hsφ).preimage_mem_nhds hU)
  have hev_f : ∀ᶠ s' in 𝓝[Icc a b] s,
      HasDerivWithinAt (φ ∘ γ) (liftField T φ ((φ ∘ γ) s', w)) (Icc a b) s' ∧
        (φ ∘ γ) s' ∈ U := by
    filter_upwards [(hγ.1 s hs).eventually_mem hN, self_mem_nhdsWithin] with s' h1 h2
    exact ⟨(hγ.2 s' h2).2 φ hφ h1.1, h1.2⟩
  have hfg := eventuallyEq_of_lipschitzOnWith hs hK hev_f hev_g (by rw [hℓs]; rfl)
  filter_upwards [hfg, (hγ.1 s hs).eventually_mem hN] with s' h1 h2
  show γ s' ∈ D
  refine (hφD _ h2.1).2 ?_
  have h3 : φ (γ s') = ℓ s' := h1
  rw [h3]

/-- **Ehresmann's fibration theorem**, for a map `π : M → E` with a fibred atlas adapted to a
closed set `D`, on an open set `Ω` covered by the chart sources and containing them. If `π` is
proper on `Ω` over a closed ball around `e₀`, then over a smaller ball `π` restricted to `Ω` is
homeomorphic to the projection from the product of the ball and the fibre over `e₀`, by a
homeomorphism respecting `D`. -/
theorem exists_trivialization [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hA : IsFibredAtlas π D A) (hD : IsClosed D) {Ω : Set M}
    (hΩ : ∀ x ∈ Ω, ∃ φ ∈ A, x ∈ φ.source) (hAΩ : ∀ φ ∈ A, φ.source ⊆ Ω)
    {e₀ : E} {r : ℝ} (hr : 0 < r) (hK : IsCompact (Ω ∩ π ⁻¹' closedBall e₀ r)) :
    ∃ ε > (0 : ℝ), ε ≤ r ∧
      ∃ Φ : ↥(Ω ∩ π ⁻¹' ball e₀ ε) ≃ₜ ↥(ball e₀ ε) × ↥(Ω ∩ π ⁻¹' {e₀}),
        (∀ x, ((Φ x).1 : E) = π x) ∧
          ∀ x : ↥(Ω ∩ π ⁻¹' ball e₀ ε), ((x : M) ∈ D ↔ ((Φ x).2 : M) ∈ D) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hπ : ∀ x ∈ Ω, ContinuousAt π x := fun x hx ↦ by
    obtain ⟨φ, hφ, hxφ⟩ := hΩ x hx
    exact hA.continuousAt_proj hφ hxφ
  obtain ⟨T, hT⟩ := exists_finset_chartBump hK (A := A) (fun x hx ↦ hΩ x hx.1)
  obtain ⟨ε₁, hε₁, Fl, hFl, hFlc⟩ := (hA.liftVectorField T).exists_flow hK
    (fun x hx ↦ hT x hx) (isCompact_closedBall (0 : E) 1)
  obtain ⟨ε, hε, hεε₁, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ r :=
    ⟨min ε₁ r, lt_min hε₁ hr, min_le_left _ _, min_le_right _ _⟩
  have hεI : ε ∈ Icc (-ε₁) ε₁ := ⟨by linarith, hεε₁⟩
  have h0I : (0 : ℝ) ∈ Icc (-ε₁) ε₁ := ⟨by linarith, hε₁.le⟩
  have hballK : ∀ y ∈ Ω, π y ∈ ball e₀ ε → y ∈ Ω ∩ π ⁻¹' closedBall e₀ r := fun y hy hb ↦
    ⟨hy, (ball_subset_closedBall.trans (closedBall_subset_closedBall hεr)) hb⟩
  have hfibK : ∀ y ∈ Ω, π y = e₀ → y ∈ Ω ∩ π ⁻¹' closedBall e₀ r := fun y hy he ↦ by
    refine ⟨hy, ?_⟩
    show π y ∈ closedBall e₀ r
    rw [he]
    exact mem_closedBall_self hr.le
  have hC : ∀ u : E, ‖u‖ < ε → ε⁻¹ • u ∈ closedBall (0 : E) 1 := by
    intro u hu
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε,
      inv_mul_le_iff₀ hε, mul_one]
    exact hu.le
  have hCneg : ∀ w ∈ closedBall (0 : E) 1, -w ∈ closedBall (0 : E) 1 := fun w hw ↦ by
    simpa using hw
  -- the projection moves linearly along the flow
  have hproj : ∀ y ∈ Ω ∩ π ⁻¹' closedBall e₀ r, ∀ w ∈ closedBall (0 : E) 1,
      π (Fl w y ε) = π y + ε • w := by
    intro y hy w hw
    have := hA.proj_eq_of_isIntegralCurveOn T (hFl y hy w hw).2 h0I hεI
    rwa [(hFl y hy w hw).1, sub_zero] at this
  -- the flow of `-w` reverses the flow of `w`
  have hrev : ∀ y ∈ Ω ∩ π ⁻¹' closedBall e₀ r, ∀ w ∈ closedBall (0 : E) 1,
      Fl w y ε ∈ Ω ∩ π ⁻¹' closedBall e₀ r → Fl (-w) (Fl w y ε) ε = y := by
    intro y hy w hw hz
    have h1 := (hFl y hy w hw).2.comp_sub (fun φ _ z ↦ liftField_neg T φ z w) ε
    have h2 := (hFl _ hz _ (hCneg w hw)).2
    have h1' := h1.mono (c := ε - ε₁) (d := ε₁) le_rfl (by linarith)
    have h2' := h2.mono (c := ε - ε₁) (d := ε₁) (by linarith) le_rfl
    have heq := h1'.eqOn h2' (t₀ := 0) ⟨by linarith, hε₁.le⟩
      (by simp [(hFl _ hz _ (hCneg w hw)).1])
    have := heq ⟨by linarith, hεε₁⟩
    simp only [sub_self] at this
    rw [← this, (hFl y hy w hw).1]
  -- the flow preserves `D`
  have hDinv : ∀ y ∈ Ω ∩ π ⁻¹' closedBall e₀ r, ∀ w ∈ closedBall (0 : E) 1,
      Fl w y ε ∈ Ω ∩ π ⁻¹' closedBall e₀ r → (y ∈ D ↔ Fl w y ε ∈ D) := by
    intro y hy w hw hz
    constructor
    · intro hyD
      exact hA.mem_of_isIntegralCurveOn hD T (hFl y hy w hw).2 h0I
        (by rw [(hFl y hy w hw).1]; exact hyD) hεI
    · intro hzD
      rw [← hrev y hy w hw hz]
      exact hA.mem_of_isIntegralCurveOn hD T (hFl _ hz _ (hCneg w hw)).2 h0I
        (by rw [(hFl _ hz _ (hCneg w hw)).1]; exact hzD) hεI
  -- the flow stays in `Ω`
  have hFlΩ : ∀ y ∈ Ω ∩ π ⁻¹' closedBall e₀ r, ∀ w ∈ closedBall (0 : E) 1, Fl w y ε ∈ Ω := by
    intro y hy w hw
    obtain ⟨φ, hφ, h⟩ :=
      (hA.liftVectorField T).exists_mem_atlas _ ((hFl y hy w hw).2.2 ε hεI).1
    exact hAΩ φ hφ h
  -- the two maps
  have hwΦ : ∀ x : ↥(Ω ∩ π ⁻¹' ball e₀ ε), ε⁻¹ • (e₀ - π x) ∈ closedBall (0 : E) 1 := by
    intro x
    apply hC
    have : dist (π x) e₀ < ε := x.2.2
    rwa [dist_comm, dist_eq_norm] at this
  have hwΨ : ∀ b : ↥(ball e₀ ε), ε⁻¹ • ((b : E) - e₀) ∈ closedBall (0 : E) 1 := by
    intro b
    apply hC
    have : dist (b : E) e₀ < ε := b.2
    rwa [dist_eq_norm] at this
  have hxK : ∀ x : ↥(Ω ∩ π ⁻¹' ball e₀ ε), (x : M) ∈ Ω ∩ π ⁻¹' closedBall e₀ r :=
    fun x ↦ hballK _ x.2.1 x.2.2
  have hΦmem : ∀ x : ↥(Ω ∩ π ⁻¹' ball e₀ ε), π (Fl (ε⁻¹ • (e₀ - π x)) x ε) = e₀ := by
    intro x
    rw [hproj _ (hxK x) _ (hwΦ x), smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    abel
  have hpK : ∀ p : ↥(ball e₀ ε) × ↥(Ω ∩ π ⁻¹' {e₀}), (p.2 : M) ∈ Ω ∩ π ⁻¹' closedBall e₀ r :=
    fun p ↦ hfibK _ p.2.2.1 p.2.2.2
  have hΨmem : ∀ p : ↥(ball e₀ ε) × ↥(Ω ∩ π ⁻¹' {e₀}),
      π (Fl (ε⁻¹ • ((p.1 : E) - e₀)) p.2 ε) = p.1 := by
    intro p
    have he : π (p.2 : M) = e₀ := p.2.2.2
    rw [hproj _ (hpK p) _ (hwΨ p.1), smul_smul, mul_inv_cancel₀ hε.ne', one_smul, he]
    abel
  let Φf : ↥(Ω ∩ π ⁻¹' ball e₀ ε) → ↥(ball e₀ ε) × ↥(Ω ∩ π ⁻¹' {e₀}) := fun x ↦
    (⟨π x, x.2.2⟩, ⟨Fl (ε⁻¹ • (e₀ - π x)) x ε, hFlΩ _ (hxK x) _ (hwΦ x), hΦmem x⟩)
  let Ψf : ↥(ball e₀ ε) × ↥(Ω ∩ π ⁻¹' {e₀}) → ↥(Ω ∩ π ⁻¹' ball e₀ ε) := fun p ↦
    ⟨Fl (ε⁻¹ • ((p.1 : E) - e₀)) p.2 ε, hFlΩ _ (hpK p) _ (hwΨ p.1), by
      show π _ ∈ ball e₀ ε
      rw [hΨmem p]
      exact p.1.2⟩
  have hΦK : ∀ x : ↥(Ω ∩ π ⁻¹' ball e₀ ε),
      Fl (ε⁻¹ • (e₀ - π x)) x ε ∈ Ω ∩ π ⁻¹' closedBall e₀ r :=
    fun x ↦ hfibK _ (hFlΩ _ (hxK x) _ (hwΦ x)) (hΦmem x)
  have hleft : LeftInverse Ψf Φf := by
    intro x
    apply Subtype.ext
    show Fl (ε⁻¹ • (π x - e₀)) (Fl (ε⁻¹ • (e₀ - π x)) x ε) ε = x
    rw [show ε⁻¹ • (π x - e₀) = -(ε⁻¹ • (e₀ - π x)) by rw [← smul_neg, neg_sub]]
    exact hrev _ (hxK x) _ (hwΦ x) (hΦK x)
  have hright : RightInverse Ψf Φf := by
    intro p
    have hb : π (Ψf p : M) = p.1 := hΨmem p
    refine Prod.ext (Subtype.ext hb) (Subtype.ext ?_)
    show Fl (ε⁻¹ • (e₀ - π (Ψf p : M))) (Ψf p : M) ε = p.2
    rw [hb, show ε⁻¹ • (e₀ - (p.1 : E)) = -(ε⁻¹ • ((p.1 : E) - e₀)) by
      rw [← smul_neg, neg_sub]]
    exact hrev _ (hpK p) _ (hwΨ p.1) (hballK _ (Ψf p).2.1 (by rw [hΨmem p]; exact p.1.2))
  have hπc : Continuous fun x : ↥(Ω ∩ π ⁻¹' ball e₀ ε) ↦ π x :=
    continuous_iff_continuousAt.2 fun x ↦ (hπ x x.2.1).comp continuous_subtype_val.continuousAt
  have hΦc : Continuous Φf := by
    refine Continuous.prodMk (Continuous.subtype_mk hπc _) (Continuous.subtype_mk ?_ _)
    refine hFlc.comp_continuous (f := fun x : ↥(Ω ∩ π ⁻¹' ball e₀ ε) ↦
      (((x : M), ε⁻¹ • (e₀ - π x)), ε)) ?_ fun x ↦ ⟨⟨hxK x, hwΦ x⟩, hεI⟩
    exact (continuous_subtype_val.prodMk
      ((continuous_const.sub hπc).const_smul ε⁻¹)).prodMk continuous_const
  have hΨc : Continuous Ψf := by
    refine Continuous.subtype_mk ?_ _
    refine hFlc.comp_continuous (f := fun p : ↥(ball e₀ ε) × ↥(Ω ∩ π ⁻¹' {e₀}) ↦
      (((p.2 : M), ε⁻¹ • ((p.1 : E) - e₀)), ε)) ?_
      fun p ↦ ⟨⟨hpK p, hwΨ p.1⟩, hεI⟩
    exact ((continuous_subtype_val.comp continuous_snd).prodMk
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).const_smul
        ε⁻¹)).prodMk continuous_const
  let Φ : ↥(Ω ∩ π ⁻¹' ball e₀ ε) ≃ₜ ↥(ball e₀ ε) × ↥(Ω ∩ π ⁻¹' {e₀}) :=
    { toFun := Φf
      invFun := Ψf
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hΦc
      continuous_invFun := hΨc }
  refine ⟨ε, hε, hεr, Φ, fun x ↦ rfl, fun x ↦ ?_⟩
  exact hDinv _ (hxK x) _ (hwΦ x) (hΦK x)

/-- **Ehresmann's fibration theorem** for the complement of `D`: under the hypotheses of
`exists_trivialization`, over a small ball around `e₀` the restriction of `π` to the
complement of `D` is homeomorphic to the projection from the product of the ball and the part
of the fibre over `e₀` outside `D`. -/
theorem exists_trivialization_compl [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hA : IsFibredAtlas π D A) (hD : IsClosed D) {Ω : Set M}
    (hΩ : ∀ x ∈ Ω, ∃ φ ∈ A, x ∈ φ.source) (hAΩ : ∀ φ ∈ A, φ.source ⊆ Ω)
    {e₀ : E} {r : ℝ} (hr : 0 < r) (hK : IsCompact (Ω ∩ π ⁻¹' closedBall e₀ r)) :
    ∃ ε > (0 : ℝ), ε ≤ r ∧
      ∃ Φ : ↥(Ω ∩ π ⁻¹' ball e₀ ε ∩ Dᶜ) ≃ₜ ↥(ball e₀ ε) × ↥(Ω ∩ π ⁻¹' {e₀} ∩ Dᶜ),
        ∀ x, ((Φ x).1 : E) = π x := by
  obtain ⟨ε, hε, hεr, Φ, h1, h2⟩ := hA.exists_trivialization hD hΩ hAΩ hr hK
  let ι : ↥(Ω ∩ π ⁻¹' ball e₀ ε ∩ Dᶜ) → ↥(Ω ∩ π ⁻¹' ball e₀ ε) := fun x ↦ ⟨x, x.2.1⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let κ : ↥(ball e₀ ε) × ↥(Ω ∩ π ⁻¹' {e₀} ∩ Dᶜ) → ↥(ball e₀ ε) × ↥(Ω ∩ π ⁻¹' {e₀}) := fun p ↦
    (p.1, ⟨p.2, p.2.2.1⟩)
  have hκ : Continuous κ :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let f : ↥(Ω ∩ π ⁻¹' ball e₀ ε ∩ Dᶜ) → ↥(ball e₀ ε) × ↥(Ω ∩ π ⁻¹' {e₀} ∩ Dᶜ) := fun x ↦
    ((Φ (ι x)).1, ⟨(Φ (ι x)).2, (Φ (ι x)).2.2, fun h ↦ x.2.2 ((h2 (ι x)).2 h)⟩)
  let g : ↥(ball e₀ ε) × ↥(Ω ∩ π ⁻¹' {e₀} ∩ Dᶜ) → ↥(Ω ∩ π ⁻¹' ball e₀ ε ∩ Dᶜ) := fun p ↦
    ⟨Φ.symm (κ p), (Φ.symm (κ p)).2, fun h ↦ p.2.2.2 (by
      have := (h2 (Φ.symm (κ p))).1 h
      rwa [Φ.apply_symm_apply] at this)⟩
  have hleft : LeftInverse g f := by
    intro x
    apply Subtype.ext
    have : κ (f x) = Φ (ι x) := rfl
    show (Φ.symm (κ (f x)) : M) = x
    rw [this, Φ.symm_apply_apply]
  have hright : RightInverse g f := by
    intro p
    have : Φ (ι (g p)) = κ p := Φ.apply_symm_apply (κ p)
    refine Prod.ext (show (Φ (ι (g p))).1 = (κ p).1 from congrArg Prod.fst this) (Subtype.ext ?_)
    show ((Φ (ι (g p))).2 : M) = p.2
    rw [this]
  have hfc : Continuous f :=
    (continuous_fst.comp (Φ.continuous.comp hι)).prodMk
      (((continuous_subtype_val.comp continuous_snd).comp (Φ.continuous.comp hι)).subtype_mk _)
  have hgc : Continuous g := ((continuous_subtype_val.comp (Φ.symm.continuous.comp hκ))).subtype_mk _
  exact ⟨ε, hε, hεr,
    { toFun := f
      invFun := g
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hfc
      continuous_invFun := hgc }, fun x ↦ h1 (ι x)⟩

end IsFibredAtlas

end Langlands.Geometry.Ehresmann
