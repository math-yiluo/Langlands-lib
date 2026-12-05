import Langlands.Analysis.SeveralComplex.Hartogs.Osgood
import Langlands.Analysis.SeveralComplex.ParametricHolomorphy
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Riemann extension across hyperplanes

A holomorphic function on the complement of a complex hyperplane in an open subset `Ω` of a
finite-dimensional complex normed space that is bounded near every point of `Ω` extends to a
holomorphic function on `Ω` (Riemann extension theorem). The coordinate form treats the
complement of finitely many coordinate hyperplanes in `ι → ℂ`.

The proof extends along the normal direction by the one-variable removable singularity theorem,
shows that the extension on the hyperplane is holomorphic by the Cauchy integral formula, and
concludes with Osgood's lemma. -/

noncomputable section

open Set Filter Metric Topology Function

namespace Langlands.Analysis.SeveralComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Riemann extension on a product: a function holomorphic on `(U \ {0}) × V` and bounded by `B`
there extends to a holomorphic function on `U × V`, still bounded by `B`. -/
theorem exists_differentiableOn_prod_extension {U : Set ℂ} {V : Set E} (hU : IsOpen U)
    (hV : IsOpen V) {f : ℂ × E → ℂ} (hf : DifferentiableOn ℂ f ((U \ {0}) ×ˢ V)) {B : ℝ}
    (hB : ∀ q ∈ (U \ {0}) ×ˢ V, ‖f q‖ ≤ B) :
    ∃ F : ℂ × E → ℂ, DifferentiableOn ℂ F (U ×ˢ V) ∧ EqOn F f ((U \ {0}) ×ˢ V) ∧
      ∀ q ∈ U ×ˢ V, ‖F q‖ ≤ B := by
  by_cases h0 : (0 : ℂ) ∈ U
  swap
  · have hU0 : U \ {0} = U := sdiff_singleton_eq_self h0
    rw [hU0] at hf hB ⊢
    exact ⟨f, hf, fun _ _ => rfl, hB⟩
  -- the slices `z ↦ f (z, w)` and their extensions across `0`
  have hslice : ∀ w ∈ V, DifferentiableOn ℂ (fun z => f (z, w)) (U \ {0}) := by
    intro w hw
    exact hf.comp ((differentiableOn_id).prodMk (differentiableOn_const w))
      fun z hz => ⟨hz, hw⟩
  have hext : ∀ w ∈ V, DifferentiableOn ℂ
      (update (fun z => f (z, w)) 0 (limUnder (𝓝[≠] 0) fun z => f (z, w))) U := by
    intro w hw
    refine Complex.differentiableOn_update_limUnder_of_bddAbove (hU.mem_nhds h0) (hslice w hw) ⟨B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hB (z, w) ⟨hz, hw⟩
  set F : ℂ × E → ℂ := fun p =>
    update (fun z => f (z, p.2)) 0 (limUnder (𝓝[≠] 0) fun z => f (z, p.2)) p.1 with hFdef
  have hFne : ∀ p : ℂ × E, p.1 ≠ 0 → F p = f p := by
    rintro ⟨z, w⟩ hz
    simp only [hFdef, update_of_ne hz]
  have hEq : EqOn F f ((U \ {0}) ×ˢ V) := fun p hp => hFne p hp.1.2
  -- the bound passes to the extension
  have hbound : ∀ q ∈ U ×ˢ V, ‖F q‖ ≤ B := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    by_cases hz0 : z = 0
    · subst hz0
      have hc : ContinuousAt
          (update (fun z => f (z, w)) 0 (limUnder (𝓝[≠] 0) fun z => f (z, w))) 0 :=
        ((hext w hw).continuousOn).continuousAt (hU.mem_nhds h0)
      have ht : Tendsto (update (fun z => f (z, w)) 0 (limUnder (𝓝[≠] 0) fun z => f (z, w)))
          (𝓝[≠] (0 : ℂ)) (𝓝 (F (0, w))) := by
        have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
        simpa [hFdef] using this
      refine le_of_tendsto ht.norm ?_
      have hmem : U \ {0} ∈ 𝓝[≠] (0 : ℂ) :=
        sdiff_mem_nhdsWithin_compl (hU.mem_nhds h0) _
      filter_upwards [hmem] with z hz
      rw [update_of_ne hz.2]
      exact hB (z, w) ⟨hz, hw⟩
    · rw [hFne (z, w) hz0]
      exact hB (z, w) ⟨⟨hz, hz0⟩, hw⟩
  -- holomorphy in the first variable
  have hF₁ : ∀ y ∈ V, DifferentiableOn ℂ (fun x => F (x, y)) U := fun y hy => hext y hy
  -- holomorphy in the second variable
  have hF₂ : ∀ x ∈ U, DifferentiableOn ℂ (fun y => F (x, y)) V := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU 0 h0
      set r : ℝ := ρ / 2 with hr
      have hr0 : 0 < r := by positivity
      have hcb : closedBall (0 : ℂ) r ⊆ U :=
        (closedBall_subset_ball (by rw [hr]; linarith)).trans hρU
      have hsphere : ∀ t ∈ sphere (0 : ℂ) |r|, t ∈ U \ {0} := by
        intro t ht
        rw [abs_of_pos hr0] at ht
        refine ⟨hcb (sphere_subset_closedBall ht), ?_⟩
        rintro rfl
        simp [hr0.ne] at ht
      -- Cauchy integral formula for each slice
      have hcauchy : ∀ y ∈ V, F (0, y) =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ t in C(0, r), (t - 0)⁻¹ • f (t, y) := by
        intro y hy
        have h := ((hext y hy).mono hcb).circleIntegral_sub_inv_smul
          (c := 0) (w := 0) (mem_ball_self hr0)
        have hcongr : (∮ t in C(0, r), (t - 0)⁻¹ •
            update (fun z => f (z, y)) 0 (limUnder (𝓝[≠] 0) fun z => f (z, y)) t) =
            ∮ t in C(0, r), (t - 0)⁻¹ • f (t, y) := by
          refine circleIntegral.integral_congr hr0.le fun t ht => ?_
          have ht' := hsphere t (by rwa [abs_of_pos hr0])
          simp only [update_of_ne ht'.2]
        rw [hcongr] at h
        rw [h, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]
      have hint : DifferentiableOn ℂ
          (fun y => ∮ t in C(0, r), (t - 0)⁻¹ • f (t, y)) V := by
        refine differentiableOn_circleIntegral_of_continuousOn hV
          (G := fun y t => (t - 0)⁻¹ • f (t, y)) ?_ ?_
        · intro p hp
          have hpt := hsphere p.2 hp.2
          have hcf : ContinuousWithinAt f ((U \ {0}) ×ˢ V) (p.2, p.1) :=
            hf.continuousOn _ ⟨hpt, hp.1⟩
          have hcf' : ContinuousAt f (p.2, p.1) :=
            hcf.continuousAt (((hU.sdiff isClosed_singleton).prod hV).mem_nhds ⟨hpt, hp.1⟩)
          refine ContinuousAt.continuousWithinAt ?_
          show ContinuousAt (fun q : E × ℂ => (q.2 - 0)⁻¹ * f (q.2, q.1)) p
          refine ContinuousAt.mul ?_ ?_
          · exact (continuousAt_snd.sub continuousAt_const).inv₀ (by simpa using hpt.2)
          · exact ContinuousAt.comp (f := fun q : E × ℂ => (q.2, q.1)) hcf'
              (continuousAt_snd.prodMk continuousAt_fst)
        · intro t ht
          have ht' := hsphere t ht
          show DifferentiableOn ℂ (fun z => (t - 0)⁻¹ * f (t, z)) V
          refine DifferentiableOn.const_mul ?_ _
          exact hf.comp ((differentiableOn_const t).prodMk differentiableOn_id)
            fun y hy => ⟨ht', hy⟩
      exact (hint.const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).congr fun y hy => by
        simp only [Pi.smul_apply]
        exact hcauchy y hy
    · have : (fun y => F (x, y)) = fun y => f (x, y) := funext fun y => hFne (x, y) hx0
      rw [this]
      exact hf.comp ((differentiableOn_const x).prodMk differentiableOn_id)
        fun y hy => ⟨⟨hx, hx0⟩, hy⟩
  refine ⟨F, differentiableOn_prod_of_locallyBounded hU hV hF₁ hF₂ ?_, hEq, hbound⟩
  intro p hp
  exact ⟨B, Filter.mem_of_superset ((hU.prod hV).mem_nhds hp) fun q hq => hbound q hq⟩

omit [FiniteDimensional ℂ E] in
/-- Holomorphic functions given near every point of an open set `Ω`, each agreeing with `f` on
the points of a dense set `D`, glue to a holomorphic function on `Ω` agreeing with `f` on
`Ω ∩ D`. -/
theorem exists_differentiableOn_of_locally {Ω D : Set E} (hD : Dense D) {f : E → ℂ}
    (h : ∀ p ∈ Ω, ∃ N : Set E, IsOpen N ∧ p ∈ N ∧ N ⊆ Ω ∧
      ∃ G : E → ℂ, DifferentiableOn ℂ G N ∧ EqOn G f (N ∩ D)) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F Ω ∧ EqOn F f (Ω ∩ D) := by
  classical
  choose N hNo hpN hNΩ G hG hGf using h
  let F : E → ℂ := fun x => if hx : x ∈ Ω then G x hx x else 0
  -- two local extensions agree on the overlap of their domains
  have hagree : ∀ x (hx : x ∈ Ω) p (hp : p ∈ Ω), x ∈ N p hp → G x hx x = G p hp x := by
    intro x hx p hp hxp
    have hopen : IsOpen (N x hx ∩ N p hp) := (hNo x hx).inter (hNo p hp)
    have heq : EqOn (G x hx) (G p hp) ((N x hx ∩ N p hp) ∩ D) := by
      intro y hy
      rw [hGf x hx ⟨hy.1.1, hy.2⟩, hGf p hp ⟨hy.1.2, hy.2⟩]
    refine heq.of_subset_closure ((hG x hx).continuousOn.mono inter_subset_left)
      ((hG p hp).continuousOn.mono inter_subset_right) inter_subset_left
      (hD.open_subset_closure_inter hopen) ⟨hpN x hx, hxp⟩
  refine ⟨F, ?_, ?_⟩
  · intro p hp
    have hev : F =ᶠ[𝓝 p] G p hp := by
      filter_upwards [(hNo p hp).mem_nhds (hpN p hp)] with x hx
      have hxΩ : x ∈ Ω := hNΩ p hp hx
      simp only [F, dite_eq_left hxΩ]
      exact hagree x hxΩ p hp hx
    have hd : DifferentiableAt ℂ (G p hp) p :=
      (hG p hp).differentiableAt ((hNo p hp).mem_nhds (hpN p hp))
    exact (hev.differentiableAt_iff.2 hd).differentiableWithinAt
  · intro x hx
    simp only [F, dite_eq_left hx.1]
    exact hGf x hx.1 ⟨hpN x hx.1, hx.2⟩

/-- The complement of the kernel of a nonzero continuous linear functional is dense. -/
theorem dense_setOf_ne_zero {ℓ : E →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) : Dense {x : E | ℓ x ≠ 0} := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (ContinuousLinearMap.ext h)
  have hsurj : Surjective ℓ := by
    intro z
    refine ⟨(z / ℓ v) • v, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  exact (dense_compl_singleton (0 : ℂ)).preimage (ℓ.isOpenMap hsurj)

/-- **Riemann extension theorem** across a hyperplane: a function holomorphic on the part of an
open set `Ω` off the hyperplane `{ℓ = 0}` and bounded near every point of `Ω` (off the
hyperplane) extends to a holomorphic function on `Ω`. -/
theorem exists_differentiableOn_extension_of_ne_zero {Ω : Set E} (hΩ : IsOpen Ω)
    (ℓ : E →L[ℂ] ℂ) {f : E → ℂ} (hf : DifferentiableOn ℂ f (Ω ∩ {x | ℓ x ≠ 0}))
    (hb : ∀ p ∈ Ω, ∃ B, ∀ᶠ q in 𝓝 p, ℓ q ≠ 0 → ‖f q‖ ≤ B) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F Ω ∧ EqOn F f (Ω ∩ {x | ℓ x ≠ 0}) := by
  by_cases hℓ : ℓ = 0
  · refine ⟨0, differentiableOn_const 0, ?_⟩
    intro x hx
    exact absurd (by simp [hℓ]) hx.2
  obtain ⟨v₀, hv₀⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (ContinuousLinearMap.ext h)
  set v : E := (ℓ v₀)⁻¹ • v₀ with hvdef
  have hv : ℓ v = 1 := by rw [hvdef, map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]
  refine exists_differentiableOn_of_locally (dense_setOf_ne_zero hℓ) fun p hp => ?_
  by_cases hp0 : ℓ p ≠ 0
  · have hopen : IsOpen (Ω ∩ {x | ℓ x ≠ 0}) :=
      hΩ.inter (isOpen_ne_fun ℓ.continuous continuous_const)
    exact ⟨_, hopen, ⟨hp, hp0⟩, inter_subset_left, f, hf, fun _ _ => rfl⟩
  push Not at hp0
  -- the affine chart `(z, k) ↦ k + (z - ℓ k) • v`, with `ℓ (Φ (z, k)) = z`
  let Φ : ℂ × E → E := fun q => q.2 + (q.1 - ℓ q.2) • v
  have hΦc : Continuous Φ := by fun_prop
  have hΦd : Differentiable ℂ Φ := by fun_prop
  have hℓΦ : ∀ q, ℓ (Φ q) = q.1 := by
    intro q
    simp only [Φ, map_add, map_smul, hv, smul_eq_mul, mul_one]
    ring
  have hΦp : Φ (0, p) = p := by simp [Φ, hp0]
  obtain ⟨B, hB⟩ := hb p hp
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hB (hΩ.mem_nhds hp))
  have hpre : Φ ⁻¹' ball p r ∈ 𝓝 ((0 : ℂ), p) := by
    apply hΦc.continuousAt.preimage_mem_nhds
    rw [hΦp]
    exact ball_mem_nhds p hr
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hpre
  rw [← ball_prod_same] at hδsub
  -- the pulled-back function on `(ball 0 δ \ {0}) × ball p δ`
  have hmaps : ∀ q ∈ (ball (0 : ℂ) δ \ {0}) ×ˢ ball p δ, Φ q ∈ Ω ∩ {x | ℓ x ≠ 0} ∧
      ‖f (Φ q)‖ ≤ B := by
    intro q hq
    have hq' : Φ q ∈ ball p r := hδsub ⟨hq.1.1, hq.2⟩
    have h1 := hrsub hq'
    have hne : ℓ (Φ q) ≠ 0 := by rw [hℓΦ]; exact hq.1.2
    exact ⟨⟨h1.2, hne⟩, h1.1 hne⟩
  obtain ⟨G', hG', -, hG'f⟩ : ∃ G' : ℂ × E → ℂ,
      DifferentiableOn ℂ G' (ball (0 : ℂ) δ ×ˢ ball p δ) ∧ True ∧
        EqOn G' (f ∘ Φ) ((ball (0 : ℂ) δ \ {0}) ×ˢ ball p δ) := by
    obtain ⟨G', h1, h2, -⟩ := exists_differentiableOn_prod_extension isOpen_ball isOpen_ball
      (f := f ∘ Φ) (hf.comp hΦd.differentiableOn fun q hq => (hmaps q hq).1)
      (B := B) fun q hq => (hmaps q hq).2
    exact ⟨G', h1, trivial, h2⟩
  -- pull back along `x ↦ (ℓ x, x)`
  let Ψ : E → ℂ × E := fun x => (ℓ x, x)
  have hΨc : Continuous Ψ := by fun_prop
  have hΦΨ : ∀ x, Φ (Ψ x) = x := by intro x; simp [Φ, Ψ]
  refine ⟨Ψ ⁻¹' (ball (0 : ℂ) δ ×ˢ ball p δ), (isOpen_ball.prod isOpen_ball).preimage hΨc,
    ⟨by simp [Ψ, hp0, hδ], mem_ball_self hδ⟩, ?_, G' ∘ Ψ, ?_, ?_⟩
  · intro x hx
    have := (hrsub (hδsub hx)).2
    rwa [hΦΨ] at this
  · exact hG'.comp (by fun_prop : Differentiable ℂ Ψ).differentiableOn fun x hx => hx
  · intro x hx
    have hx' : Ψ x ∈ (ball (0 : ℂ) δ \ {0}) ×ˢ ball p δ :=
      ⟨⟨hx.1.1, by simpa [Ψ] using hx.2⟩, hx.1.2⟩
    simp only [comp_apply]
    rw [hG'f hx', comp_apply, hΦΨ]

/-- The set where all coordinates indexed by `S` are nonzero is open. -/
theorem isOpen_setOf_forall_ne_zero {ι : Type*} [Fintype ι] (S : Finset ι) :
    IsOpen {w : ι → ℂ | ∀ i ∈ S, w i ≠ 0} := by
  have : {w : ι → ℂ | ∀ i ∈ S, w i ≠ 0} = ⋂ i ∈ S, {w : ι → ℂ | w i ≠ 0} := by
    ext w; simp
  rw [this]
  exact isOpen_biInter_finset fun i _ => isOpen_ne_fun (continuous_apply i) continuous_const

/-- A continuous function bounded by `B` on the points of an open set `N` off a hyperplane
`{ℓ = 0}` is bounded by `B` on `N`. -/
theorem norm_le_of_forall_ne_zero {ℓ : E →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) {N : Set E} (hN : IsOpen N)
    {g : E → ℂ} (hg : ContinuousOn g N) {B : ℝ} (hB : ∀ x ∈ N, ℓ x ≠ 0 → ‖g x‖ ≤ B) :
    ∀ x ∈ N, ‖g x‖ ≤ B := by
  intro x hx
  have hcl : x ∈ closure (N ∩ {y | ℓ y ≠ 0}) :=
    (dense_setOf_ne_zero hℓ).open_subset_closure_inter hN hx
  have : (𝓝[N ∩ {y | ℓ y ≠ 0}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hc : ContinuousAt g x := hg.continuousAt (hN.mem_nhds hx)
  refine le_of_tendsto (hc.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := N ∩ {y | ℓ y ≠ 0}))) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hB y hy.1 hy.2

/-- **Riemann extension theorem** across coordinate hyperplanes: a function on `ι → ℂ` that is
holomorphic on the points of an open set `Ω` whose coordinates indexed by `S` are all nonzero,
and bounded near every point of `Ω` on such points, extends to a holomorphic function on `Ω`. -/
theorem exists_differentiableOn_extension_coord {ι : Type*} [Fintype ι] (S : Finset ι)
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) {f : (ι → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (Ω ∩ {w | ∀ i ∈ S, w i ≠ 0}))
    (hb : ∀ p ∈ Ω, ∃ B, ∀ᶠ q in 𝓝 p, (∀ i ∈ S, q i ≠ 0) → ‖f q‖ ≤ B) :
    ∃ F : (ι → ℂ) → ℂ, DifferentiableOn ℂ F Ω ∧ EqOn F f (Ω ∩ {w | ∀ i ∈ S, w i ≠ 0}) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨f, ?_, fun _ _ => rfl⟩
    simpa using hf
  | insert j S hj IH =>
    set Ω₁ := Ω ∩ {w : ι → ℂ | ∀ i ∈ S, w i ≠ 0} with hΩ₁
    have hΩ₁o : IsOpen Ω₁ := hΩ.inter (isOpen_setOf_forall_ne_zero S)
    let ℓ : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have hℓ : ℓ ≠ 0 := by
      intro h
      have := congrArg (fun L : (ι → ℂ) →L[ℂ] ℂ => L (fun _ => 1)) h
      simp [ℓ] at this
    have hset : Ω₁ ∩ {x | ℓ x ≠ 0} = Ω ∩ {w | ∀ i ∈ insert j S, w i ≠ 0} := by
      ext w
      simp only [hΩ₁, mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp, ℓ,
        ContinuousLinearMap.proj_apply]
      tauto
    obtain ⟨F₁, hF₁, hF₁f⟩ := exists_differentiableOn_extension_of_ne_zero hΩ₁o ℓ
      (f := f) (by rw [hset]; exact hf) (by
        intro p hp
        obtain ⟨B, hB⟩ := hb p hp.1
        refine ⟨B, ?_⟩
        filter_upwards [hB, hΩ₁o.mem_nhds hp] with q hq hq₁ hqj
        refine hq ?_
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hqj
        · exact hq₁.2 i hi)
    rw [hset] at hF₁f
    have hgood : ∀ x : ι → ℂ, x j ≠ 0 → (∀ i ∈ S, x i ≠ 0) → ∀ i ∈ insert j S, x i ≠ 0 := by
      intro x hxj hxS i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hxj
      · exact hxS i hi
    obtain ⟨F, hF, hFF₁⟩ := IH (f := F₁) hF₁ (by
      intro p hp
      obtain ⟨B, hB⟩ := hb p hp
      obtain ⟨N, hNsub, hNo, hpN⟩ := _root_.mem_nhds_iff.1 (inter_mem hB (hΩ.mem_nhds hp))
      refine ⟨B, Filter.mem_of_superset (hNo.mem_nhds hpN) fun q hqN hqS => ?_⟩
      refine norm_le_of_forall_ne_zero hℓ (hNo.inter hΩ₁o)
        (hF₁.continuousOn.mono inter_subset_right) ?_ q ⟨hqN, (hNsub hqN).2, hqS⟩
      intro x hx hxj
      have hxg := hgood x hxj hx.2.2
      rw [hF₁f ⟨hx.2.1, hxg⟩]
      exact (hNsub hx.1).1 hxg)
    refine ⟨F, hF, fun x hx => ?_⟩
    have hxS : ∀ i ∈ S, x i ≠ 0 := fun i hi => hx.2 i (Finset.mem_insert_of_mem hi)
    rw [hFF₁ ⟨hx.1, hxS⟩, hF₁f hx]

end Langlands.Analysis.SeveralComplex
