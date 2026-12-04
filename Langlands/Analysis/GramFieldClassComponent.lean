import Langlands.Analysis.GramFieldL2Realization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Finite class decompositions of Gram-integral realizations

A finite family of bounded operators `T c : H →L[ℂ] G c` is a *class decomposition* of a
subspace `D` of a complex inner product space `H` (`IsClassDecomposition D T`) if
`∑ c, ‖T c x‖ ^ 2 = ‖x‖ ^ 2` for `x ∈ D` and every `T c` vanishes on `Dᗮ`.

* `exists_partialIsometry_of_inner_eq`: if two families `f i` in `H` and `g i` in `G` (both
  complete) have the same Gram matrix, there is a bounded operator `T` with `T (f i) = g i`,
  isometric on the closed span of the `f i` and zero on the vectors orthogonal to every `f i`.
* `exists_classDecomposition_choleskyField`: if `⟪f i, f j⟫ = ∑ c, ∫ K c z i j ∂μ c` for finitely
  many measurable fields `K c` of positive semidefinite kernels on `ℕ` with integrable diagonal,
  there is a class decomposition of the closed span of the `f n` by operators
  `T c : H →L[ℂ] L²(μ c; ℓ²(ℕ))` with `T c (f n) = choleskyField (μ c) (K c) _ _ n`.
* `IsClassDecomposition.exists_ne_zero`: a vector `y` with `⟪v, y⟫ ≠ 0` for some `v ∈ D`, `D`
  admitting an orthogonal projection, has a nonzero component `T c y`.
* `IsClassDecomposition.apply_eq_zero_of_multipliers`: let `D` admit an orthogonal projection
  and let the target spaces be `L²(μ c; E)`. Suppose bounded operators `M k` preserve `D`,
  commute on `D` with a bounded operator `R` that preserves `D` and `Dᗮ`, and act on the class
  components of vectors of `D` almost everywhere by multiplication by functions `h k c`. If
  the `h k c` are almost everywhere strongly measurable, bounded almost everywhere by one
  constant `C`, and converge almost everywhere to `1` for `c = c₀` and to `0` for `c ≠ c₀`,
  then the kernel of `T c₀` is invariant under `R`.
-/

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal Topology
open MeasureTheory Filter

set_option autoImplicit false

namespace Langlands.Analysis

section PartialIsometry

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- **Partial isometry from equal Gram matrices.** If `⟪g i, g j⟫ = ⟪f i, f j⟫` for all `i j`,
there is a bounded operator `T` with `T (f i) = g i` for all `i`, which is isometric on the
closed span of the `f i` and vanishes on every vector orthogonal to all `f i`. -/
theorem exists_partialIsometry_of_inner_eq {ι : Type*} (f : ι → H) (g : ι → G)
    (hfg : ∀ i j, ⟪g i, g j⟫_ℂ = ⟪f i, f j⟫_ℂ) :
    ∃ T : H →L[ℂ] G, (∀ i, T (f i) = g i) ∧
      (∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure, ‖T x‖ = ‖x‖) ∧
      (∀ x, (∀ i, ⟪f i, x⟫_ℂ = 0) → T x = 0) := by
  set V := Submodule.span ℂ (Set.range f) with hV
  set D := V.topologicalClosure with hD
  set S : Set (H × G) := Set.range fun i => (f i, g i) with hS
  have hSinner : ∀ s ∈ S, ∀ t ∈ S, ⟪s.2, t.2⟫_ℂ = ⟪s.1, t.1⟫_ℂ := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hfg i j
  obtain ⟨T₁, hT₁⟩ := exists_continuousLinearMap_of_inner_eq S hSinner
  have hT₁f : ∀ i, T₁ (f i) = g i := fun i => hT₁ _ ⟨i, rfl⟩
  set L : H →ₗ[ℂ] H × G := LinearMap.id.prod (T₁ : H →ₗ[ℂ] G) with hL
  have hLS : L '' Set.range f = S := by
    rw [← Set.range_comp, hS]
    congr 1
    funext i
    simp [hL, hT₁f]
  have hspan : Set.EqOn (fun x => ‖T₁ x‖) (fun x => ‖x‖) (V : Set H) := by
    intro x hx
    have hmem : L x ∈ Submodule.span ℂ S := by
      rw [← hLS, ← Submodule.map_span]
      exact Submodule.mem_map_of_mem hx
    have h := inner_snd_eq_inner_fst_of_mem_span hSinner hmem hmem
    change ⟪T₁ x, T₁ x⟫_ℂ = ⟪x, x⟫_ℂ at h
    simp only
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h]
  have hclos : ∀ x ∈ D, ‖T₁ x‖ = ‖x‖ := by
    intro x hx
    rw [← SetLike.mem_coe, hD, Submodule.topologicalClosure_coe] at hx
    exact hspan.closure (by fun_prop) continuous_norm hx
  have hfD : ∀ i, f i ∈ D := fun i =>
    Submodule.le_topologicalClosure V (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨T₁.comp D.starProjection, fun i => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.2 (hfD i), hT₁f]
  · rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.2 hx, hclos x hx]
  · have hker : V ≤ LinearMap.ker (innerₛₗ ℂ x) := by
      rw [hV, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simpa using inner_eq_zero_symm.1 (hx i)
    have hxD : x ∈ Dᗮ := by
      rw [hD, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
      intro u hu
      simpa using hker hu
    rw [ContinuousLinearMap.comp_apply, (Submodule.starProjection_apply_eq_zero_iff (K := D)).2 hxD,
      map_zero]

end PartialIsometry

section ClassDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {κ : Type*} [Fintype κ] {G : κ → Type*} [∀ c, NormedAddCommGroup (G c)]
  [∀ c, InnerProductSpace ℂ (G c)]

/-- A finite family of bounded operators `T c : H →L[ℂ] G c` is a class decomposition of the
subspace `D` if the squared norms of the components add up to the squared norm on `D`, and every
component vanishes on the orthogonal complement of `D`. -/
structure IsClassDecomposition (D : Submodule ℂ H) (T : ∀ c, H →L[ℂ] G c) : Prop where
  /-- On `D` the squared norms of the components add up to the squared norm. -/
  sum_norm_sq : ∀ x ∈ D, ∑ c, ‖T c x‖ ^ 2 = ‖x‖ ^ 2
  /-- Every component vanishes on `Dᗮ`. -/
  apply_eq_zero : ∀ x ∈ Dᗮ, ∀ c, T c x = 0

namespace IsClassDecomposition

variable {D : Submodule ℂ H} {T : ∀ c, H →L[ℂ] G c}

/-- Each component of a vector of `D` has norm at most the norm of the vector. -/
theorem norm_apply_le (hT : IsClassDecomposition D T) {x : H} (hx : x ∈ D) (c : κ) :
    ‖T c x‖ ≤ ‖x‖ := by
  have hsq : ‖T c x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← hT.sum_norm_sq x hx]
    exact Finset.single_le_sum (f := fun c => ‖T c x‖ ^ 2) (fun c _ => sq_nonneg _)
      (Finset.mem_univ c)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- A vector of `D` all of whose components vanish is zero. -/
theorem eq_zero_of_forall_apply_eq_zero (hT : IsClassDecomposition D T) {x : H} (hx : x ∈ D)
    (h0 : ∀ c, T c x = 0) : x = 0 := by
  have h := hT.sum_norm_sq x hx
  simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h.symm)

/-- The components of a vector are the components of its orthogonal projection to `D`. -/
theorem apply_starProjection (hT : IsClassDecomposition D T) [D.HasOrthogonalProjection]
    (x : H) (c : κ) : T c (D.starProjection x) = T c x := by
  have h := hT.apply_eq_zero _ (D.sub_starProjection_mem_orthogonal x) c
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-- **Nonvanishing of a component.** If `y` is not orthogonal to `D`, some component of `y` is
nonzero. -/
theorem exists_ne_zero (hT : IsClassDecomposition D T) [D.HasOrthogonalProjection] {v y : H}
    (hv : v ∈ D) (hvy : ⟪v, y⟫_ℂ ≠ 0) : ∃ c, T c y ≠ 0 := by
  by_contra! hcon
  have hP : D.starProjection y = 0 :=
    hT.eq_zero_of_forall_apply_eq_zero (D.starProjection_apply_mem y)
      (fun c => (hT.apply_starProjection y c).trans (hcon c))
  have hy : y ∈ Dᗮ := (Submodule.starProjection_apply_eq_zero_iff (K := D)).1 hP
  exact hvy (Submodule.inner_right_of_mem_orthogonal hv hy)

end IsClassDecomposition

end ClassDecomposition

section L2

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The squared norm of an element of `L²(μ; E)` is the integral of the squared pointwise
norm. -/
theorem norm_sq_eq_integral_norm_sq (g : Lp E 2 μ) : ‖g‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact (@norm_sq_eq_re_inner ℂ _ _ _ _ (g z)).symm

/-- If `T` acts almost everywhere as multiplication by `h`, the squared norm of `T`-images is
the integral of `‖h z‖ ^ 2 * ‖g z‖ ^ 2`. -/
theorem norm_sq_eq_integral_of_ae_eq_smul {g g' : Lp E 2 μ} {h : Z → ℂ}
    (hg : g' =ᵐ[μ] fun z => h z • g z) :
    ‖g'‖ ^ 2 = ∫ z, ‖h z‖ ^ 2 * ‖g z‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_integral_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hg] with z hz
  rw [hz, norm_smul, mul_pow]

omit [InnerProductSpace ℂ E] in
/-- **Dominated convergence for multipliers.** If `h k` are almost everywhere strongly
measurable, bounded almost everywhere by `C` and converge almost everywhere to `h'`, then
`∫ ‖h k z‖ ^ 2 * ‖g z‖ ^ 2` converges to `∫ ‖h' z‖ ^ 2 * ‖g z‖ ^ 2` for every `g ∈ L²(μ; E)`. -/
theorem tendsto_integral_norm_sq_mul (g : Lp E 2 μ) (h : ℕ → Z → ℂ) (h' : Z → ℂ)
    (hmeas : ∀ k, AEStronglyMeasurable (h k) μ) (C : ℝ) (hC : ∀ k, ∀ᵐ z ∂μ, ‖h k z‖ ≤ C)
    (hlim : ∀ᵐ z ∂μ, Tendsto (fun k => h k z) atTop (𝓝 (h' z))) :
    Tendsto (fun k => ∫ z, ‖h k z‖ ^ 2 * ‖g z‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ z, ‖h' z‖ ^ 2 * ‖g z‖ ^ 2 ∂μ)) := by
  have hgint : Integrable (fun z => ‖g z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  refine tendsto_integral_of_dominated_convergence (fun z => C ^ 2 * ‖g z‖ ^ 2)
    (fun k => ((hmeas k).norm.pow 2).mul ((Lp.aestronglyMeasurable g).norm.pow 2)) ?_ ?_ ?_
  · exact hgint.const_mul _
  · intro k
    filter_upwards [hC k] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
  · filter_upwards [hlim] with z hz
    exact ((continuous_norm.tendsto _).comp hz).pow 2 |>.mul_const _

end L2

section Multipliers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {Z : κ → Type*} [∀ c, MeasurableSpace (Z c)]
  {μ : ∀ c, Measure (Z c)} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Kernel invariance from multipliers.** Let `D` admit an orthogonal projection, let `T` be a
class decomposition of `D` with values in `L²(μ c; E)`, and let `R` be a bounded operator
preserving `D` and `Dᗮ`. Suppose bounded operators `M k` preserve `D`, commute with `R` on
`D`, and act on the components of vectors of `D` almost everywhere as multiplication by
functions `h k c`, which are almost everywhere strongly measurable, bounded almost everywhere by one constant `C`, and converge almost
everywhere to `1` for `c = c₀` and to `0` for `c ≠ c₀`. Then `T c₀ x = 0` implies
`T c₀ (R x) = 0`. -/
theorem IsClassDecomposition.apply_eq_zero_of_multipliers {D : Submodule ℂ H}
    [D.HasOrthogonalProjection] {T : ∀ c, H →L[ℂ] Lp E 2 (μ c)}
    (hT : IsClassDecomposition D T) (R : H →L[ℂ] H) (hRD : ∀ x ∈ D, R x ∈ D)
    (hRDperp : ∀ x ∈ Dᗮ, R x ∈ Dᗮ) (M : ℕ → H →L[ℂ] H) (hMD : ∀ k, ∀ x ∈ D, M k x ∈ D)
    (hMR : ∀ k, ∀ x ∈ D, M k (R x) = R (M k x)) (h : ℕ → ∀ c, Z c → ℂ)
    (hmeas : ∀ k c, AEStronglyMeasurable (h k c) (μ c)) (C : ℝ)
    (hC : ∀ k c, ∀ᵐ z ∂μ c, ‖h k c z‖ ≤ C)
    (hM : ∀ k c, ∀ x ∈ D, T c (M k x) =ᵐ[μ c] fun z => h k c z • T c x z) (c₀ : κ)
    (hlim : ∀ c, ∀ᵐ z ∂μ c,
      Tendsto (fun k => h k c z) atTop (𝓝 (if c = c₀ then (1 : ℂ) else 0)))
    {x : H} (hx : T c₀ x = 0) : T c₀ (R x) = 0 := by
  set xD := D.starProjection x with hxD
  have hxDmem : xD ∈ D := D.starProjection_apply_mem x
  have hxperp : x - xD ∈ Dᗮ := D.sub_starProjection_mem_orthogonal x
  have hTxD : T c₀ xD = 0 := (hT.apply_starProjection x c₀).trans hx
  -- squared norms of multiplier images of vectors of `D`
  have hnorm : ∀ k, ∀ w ∈ D, ‖M k w‖ ^ 2 =
      ∑ c, ∫ z, ‖h k c z‖ ^ 2 * ‖T c w z‖ ^ 2 ∂μ c := fun k w hw => by
    rw [← hT.sum_norm_sq _ (hMD k w hw)]
    exact Finset.sum_congr rfl fun c _ => norm_sq_eq_integral_of_ae_eq_smul (hM k c w hw)
  -- the multiplier images of `xD` tend to zero
  have hlimc : ∀ c, ∫ z, ‖(if c = c₀ then (1 : ℂ) else 0)‖ ^ 2 * ‖T c xD z‖ ^ 2 ∂μ c = 0 := by
    intro c
    by_cases hc : c = c₀
    · subst hc
      rw [hTxD]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero E 2 (μ c)] with z hz
      simp only [Pi.zero_apply] at hz ⊢
      rw [hz, norm_zero]
      ring
    · simp [hc]
  have hMx : Tendsto (fun k => ‖M k xD‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm _ xD hxDmem]
    have := tendsto_finsetSum (Finset.univ : Finset κ) fun c _ =>
      tendsto_integral_norm_sq_mul (T c xD) (fun k => h k c) _ (fun k => hmeas k c) C
        (fun k => hC k c) (hlim c)
    simpa [hlimc] using this
  have hMx' : Tendsto (fun k => ‖M k xD‖) atTop (𝓝 0) := by
    have := hMx.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  -- the component `T c₀ (R xD)` vanishes
  set u := T c₀ (R xD) with hu
  have hRxD : R xD ∈ D := hRD xD hxDmem
  have hup : Tendsto (fun k => ‖T c₀ (M k (R xD))‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
    have h1 : ∀ k, ‖T c₀ (M k (R xD))‖ ^ 2 = ∫ z, ‖h k c₀ z‖ ^ 2 * ‖u z‖ ^ 2 ∂μ c₀ :=
      fun k => norm_sq_eq_integral_of_ae_eq_smul (hM k c₀ (R xD) hRxD)
    have h2 : ‖u‖ ^ 2 = ∫ z, ‖(if c₀ = c₀ then (1 : ℂ) else 0)‖ ^ 2 * ‖u z‖ ^ 2 ∂μ c₀ := by
      simp [norm_sq_eq_integral_norm_sq]
    simp_rw [h1]
    rw [h2]
    exact tendsto_integral_norm_sq_mul u (fun k => h k c₀) _ (fun k => hmeas k c₀) C
      (fun k => hC k c₀) (hlim c₀)
  have hdown : Tendsto (fun k => ‖T c₀ (M k (R xD))‖ ^ 2) atTop (𝓝 0) := by
    have hb : Tendsto (fun k => (‖R‖ * ‖M k xD‖) ^ 2) atTop (𝓝 0) := by
      simpa using ((hMx'.const_mul ‖R‖).pow 2)
    refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) hb
    have hle : ‖T c₀ (M k (R xD))‖ ≤ ‖R‖ * ‖M k xD‖ := by
      calc ‖T c₀ (M k (R xD))‖ ≤ ‖M k (R xD)‖ := hT.norm_apply_le (hMD k _ hRxD) c₀
        _ = ‖R (M k xD)‖ := by rw [hMR k xD hxDmem]
        _ ≤ ‖R‖ * ‖M k xD‖ := R.le_opNorm _
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hu0 : u = 0 := by
    have := tendsto_nhds_unique hup hdown
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  -- conclusion
  have hsplit : R x = R xD + R (x - xD) := by rw [← map_add, add_sub_cancel]
  rw [hsplit, map_add, ← hu, hu0, hT.apply_eq_zero _ (hRDperp _ hxperp) c₀, add_zero]

end Multipliers

section Existence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {κ : Type*} [Fintype κ] {Z : κ → Type*} [∀ c, MeasurableSpace (Z c)]

/-- **Finite class realization.** If the Gram matrix of a sequence `f n` is the sum over finitely
many classes `c` of the integrals of measurable fields `K c` of positive semidefinite kernels
with integrable diagonal, there are bounded operators `T c : H →L[ℂ] L²(μ c; ℓ²(ℕ))` forming a
class decomposition of the closed span of the `f n`, with `T c (f n)` the Cholesky field of
index `n` of `K c`. -/
theorem exists_classDecomposition_choleskyField (μ : ∀ c, Measure (Z c))
    (K : ∀ c, Z c → PositiveKernel ℕ) (hK : ∀ c i j, Measurable fun z => K c z i j)
    (hint : ∀ c n, Integrable (fun z => K c z n n) (μ c)) (f : ℕ → H)
    (hgram : ∀ i j, ⟪f i, f j⟫_ℂ = ∑ c, ∫ z, K c z i j ∂μ c) :
    ∃ T : ∀ c, H →L[ℂ] Lp (lp (fun _ : ℕ => ℂ) 2) 2 (μ c),
      IsClassDecomposition (Submodule.span ℂ (Set.range f)).topologicalClosure T ∧
      ∀ c n, T c (f n) = choleskyField (μ c) (K c) (hK c) (hint c) n := by
  set G := PiLp 2 fun c => Lp (lp (fun _ : ℕ => ℂ) 2) 2 (μ c)
  set g : ℕ → G := fun n => WithLp.toLp 2 fun c => choleskyField (μ c) (K c) (hK c) (hint c) n
    with hg
  have hfg : ∀ i j, ⟪g i, g j⟫_ℂ = ⟪f i, f j⟫_ℂ := by
    intro i j
    rw [PiLp.inner_apply, hgram]
    exact Finset.sum_congr rfl fun c _ => inner_choleskyField (μ c) (K c) (hK c) (hint c) i j
  obtain ⟨T, hTf, hTiso, hTperp⟩ := exists_partialIsometry_of_inner_eq f g hfg
  refine ⟨fun c => (PiLp.proj 2 _ c).comp T, ⟨fun x hx => ?_, fun x hx c => ?_⟩, fun c n => ?_⟩
  · rw [← hTiso x hx, PiLp.norm_sq_eq_of_L2]
    rfl
  · have hx' : ∀ n, ⟪f n, x⟫_ℂ = 0 := fun n =>
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))) hx
    simp [hTperp x hx']
  · simp [hTf n, hg]

end Existence

end Langlands.Analysis
