import Langlands.MathlibBase

/-!
# Smooth extension across a thin singular set

Let `Ω` be an open subset of a real normed space `V`, `A` an open set dense in `Ω` (the regular
points) and `S` a set of *good* singular points. Call a segment from `y ∈ A` to `y' ∈ A`
generic when it leaves `A` only at finitely many points, all in `S` (`IsGenericSegment`), and
suppose that generic segments are dense in `Ω × Ω`. A function `h` that is smooth on `A`, has
derivatives of every order bounded on `A` near every point of `Ω`, and whose derivatives of
every order have limits within `A` at the points of `S`, extends to a smooth function on `Ω`:
the extension by limits `extendFrom A h` is `C^∞` on `Ω`
(`contDiffOn_extendFrom_of_genericSegments`).

The proof runs along generic segments: the restriction of a derivative to such a segment,
glued at its finitely many singular points by the limits, is differentiable on the whole
segment (`hasDerivAt_of_eventually_hasDerivAt_of_ne`), so the mean value inequality gives
Lipschitz bounds on `A` (`norm_sub_le_of_isGenericSegment`). These give the continuous
extensions of all derivatives to `Ω`, and the extension of the derivative is the derivative of
the extension (`hasFDerivAt_extendFrom_of_genericSegments`).

When `V` is finite-dimensional and the singular points lie on finitely many hyperplanes, with the
bad singular points on finitely many codimension-two subspaces, generic segments are dense
(`subset_closure_genericSegments_of_hyperplanes`). At a point of a single hyperplane, a
function with bounded derivative on both sides has a limit as soon as its one-sided limits
along one transversal line agree (`exists_tendsto_of_sides`).
-/

noncomputable section

open Filter Topology Set

open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Analysis

section OneDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real function with derivative `g` at every point of a punctured neighbourhood of `x`,
with `f` and `g` continuous at `x`, has derivative `g x` at `x`. This is the local form of
`hasDerivAt_of_hasDerivAt_of_ne`. -/
theorem hasDerivAt_of_eventually_hasDerivAt_of_ne {f g : ℝ → E} {x : ℝ}
    (hd : ∀ᶠ y in 𝓝[≠] x, HasDerivAt f (g y) y) (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) : HasDerivAt f (g x) x := by
  have hd' : ∀ᶠ y in 𝓝 x, y ≠ x → HasDerivAt f (g y) y := eventually_nhdsWithin_iff.1 hd
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hd'
  have A : HasDerivWithinAt f (g x) (Ici x) x := by
    have hs : Ioo x (x + ε) ∈ 𝓝[>] x := Ioo_mem_nhdsGT (by linarith)
    have hdiff : ∀ y ∈ Ioo x (x + ε), HasDerivAt f (g y) y := fun y hy =>
      hball (by rw [Real.dist_eq, abs_of_pos (by linarith [hy.1])]; linarith [hy.2])
        (ne_of_gt hy.1)
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun y hy => (hdiff y hy).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt hs
    have : Tendsto g (𝓝[>] x) (𝓝 (g x)) := tendsto_inf_left hg
    apply this.congr'
    filter_upwards [hs] with y hy
    exact (hdiff y hy).deriv.symm
  have B : HasDerivWithinAt f (g x) (Iic x) x := by
    have hs : Ioo (x - ε) x ∈ 𝓝[<] x := Ioo_mem_nhdsLT (by linarith)
    have hdiff : ∀ y ∈ Ioo (x - ε) x, HasDerivAt f (g y) y := fun y hy =>
      hball (by rw [Real.dist_eq, abs_of_neg (by linarith [hy.2])]; linarith [hy.1])
        (ne_of_lt hy.2)
    apply hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun y hy => (hdiff y hy).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt hs
    have : Tendsto g (𝓝[<] x) (𝓝 (g x)) := tendsto_inf_left hg
    apply this.congr'
    filter_upwards [hs] with y hy
    exact (hdiff y hy).deriv.symm
  simpa using B.union A

end OneDim

section Segments

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Generic segments**: `y, y' ∈ A`, and the segment from `y` to `y'` leaves `A` only at
finitely many points, all in `S`. -/
def IsGenericSegment (A S : Set V) (y y' : V) : Prop :=
  y ∈ A ∧ y' ∈ A ∧ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ y + t • (y' - y) ∉ A}.Finite ∧
    ∀ t ∈ Icc (0 : ℝ) 1, y + t • (y' - y) ∉ A → y + t • (y' - y) ∈ S

/-- An inequality between functions continuous at a point of the closure of a set where it
holds. -/
theorem le_of_mem_closure_of_forall_le {X : Type*} [TopologicalSpace X] {G : Set X} {x : X}
    (hx : x ∈ closure G) {u v : X → ℝ} (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (h : ∀ z ∈ G, u z ≤ v z) : u x ≤ v x := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact le_of_tendsto_of_tendsto (hu.tendsto.mono_left nhdsWithin_le_nhds)
    (hv.tendsto.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall h)

/-- **The mean value inequality along a generic segment.** Let `φ` have derivative `φ'` on the
open set `A`, with `φ'` continuous on `A`, and let `φ` and `φ'` have limits at the points of
`S` within `A`. If `‖φ'‖ ≤ C` at the points of a generic segment from `y` to `y'` that lie in
`A`, then `‖φ y' - φ y‖ ≤ C ‖y' - y‖`. -/
theorem norm_sub_le_of_isGenericSegment {A S : Set V} (hA : IsOpen A)
    {φ : V → F} {φ' : V → V →L[ℝ] F} (hd : ∀ z ∈ A, HasFDerivAt φ (φ' z) z)
    (hφ' : ContinuousOn φ' A)
    (hφS : ∀ s ∈ S, ∃ L, Tendsto φ (𝓝[A] s) (𝓝 L))
    (hφ'S : ∀ s ∈ S, ∃ L, Tendsto φ' (𝓝[A] s) (𝓝 L))
    {y y' : V} (hg : IsGenericSegment A S y y') {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (y' - y) ∈ A → ‖φ' (y + t • (y' - y))‖ ≤ C) :
    ‖φ y' - φ y‖ ≤ C * ‖y' - y‖ := by
  obtain ⟨hy, hy', hfin, hS⟩ := hg
  have hφc : ContinuousOn φ A := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  set γ : ℝ → V := fun t => y + t • (y' - y) with hγ
  have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγd : ∀ t, HasDerivAt γ (y' - y) t := fun t => by
    have := ((hasDerivAt_id t).smul_const (y' - y)).const_add y
    simpa only [id, one_smul] using this
  set ψ : ℝ → F := fun t => extendFrom A φ (γ t) with hψ
  set ψ' : ℝ → F := fun t => extendFrom A φ' (γ t) (y' - y) with hψ'
  -- at the points of the segment in `A`
  have hin : ∀ t, γ t ∈ A → HasDerivAt ψ (ψ' t) t ∧ ψ t = φ (γ t) ∧
      ψ' t = φ' (γ t) (y' - y) := by
    intro t ht
    have hev : ∀ᶠ t' in 𝓝 t, γ t' ∈ A := hγc.continuousAt.preimage_mem_nhds (hA.mem_nhds ht)
    have heq : ψ =ᶠ[𝓝 t] φ ∘ γ := by
      filter_upwards [hev] with t' ht'
      exact extendFrom_extends hφc _ ht'
    have h1 : ψ' t = φ' (γ t) (y' - y) := by
      simp only [hψ', extendFrom_extends hφ' _ ht]
    refine ⟨?_, extendFrom_extends hφc _ ht, h1⟩
    rw [h1]
    exact (((hd _ ht).comp_hasDerivAt t (hγd t))).congr_of_eventuallyEq heq
  have h0 : γ 0 = y := by simp [hγ]
  have h1 : γ 1 = y' := by simp [hγ]
  -- the singular parameters: isolated, with `ψ` and `ψ'` continuous there
  have hsing : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ A →
      (∀ᶠ t' in 𝓝[≠] t, γ t' ∈ A ∧ t' ∈ Icc (0 : ℝ) 1) ∧ ContinuousAt ψ t ∧
        ContinuousAt ψ' t := by
    intro t ht hnt
    have ht0 : t ≠ 0 := fun h => hnt (h ▸ h0 ▸ hy)
    have ht1 : t ≠ 1 := fun h => hnt (h ▸ h1 ▸ hy')
    have hIoo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    have hev1 : ∀ᶠ t' in 𝓝 t, t' ∉ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∉ A} \ {t} :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
    have hev : ∀ᶠ t' in 𝓝[≠] t, γ t' ∈ A ∧ t' ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [nhdsWithin_le_nhds hev1,
        nhdsWithin_le_nhds (Icc_mem_nhds hIoo.1 hIoo.2), self_mem_nhdsWithin] with t' h1' h2' h3'
      exact ⟨not_not.1 fun hA' => h1' ⟨⟨h2', hA'⟩, h3'⟩, h2'⟩
    have hsS := hS t ht hnt
    have hγt : Tendsto γ (𝓝[≠] t) (𝓝[A] (γ t)) :=
      tendsto_nhdsWithin_iff.2 ⟨hγc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        hev.mono fun _ h => h.1⟩
    refine ⟨hev, ?_, ?_⟩
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have := (tendsto_extendFrom (hφS _ hsS)).comp hγt
      refine this.congr' ?_
      filter_upwards [hev] with t' h
      exact ((hin t' h.1).2.1).symm
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have := ((ContinuousLinearMap.apply ℝ F (y' - y)).continuous.tendsto _).comp
        ((tendsto_extendFrom (hφ'S _ hsS)).comp hγt)
      refine this.congr' ?_
      filter_upwards [hev] with t' h
      exact ((hin t' h.1).2.2).symm
  -- the derivative on the whole segment
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    by_cases htA : γ t ∈ A
    · exact (hin t htA).1
    · obtain ⟨hev, hc, hc'⟩ := hsing t ht htA
      exact hasDerivAt_of_eventually_hasDerivAt_of_ne
        (hev.mono fun t' h => (hin t' h.1).1) hc hc'
  -- the bound on the whole segment
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ' t‖ ≤ C * ‖y' - y‖ := by
    intro t ht
    have hpt : ∀ t' ∈ Icc (0 : ℝ) 1, γ t' ∈ A → ‖ψ' t'‖ ≤ C * ‖y' - y‖ := fun t' ht' hA' => by
      rw [(hin t' hA').2.2]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC t' ht' hA') (norm_nonneg _))
    by_cases htA : γ t ∈ A
    · exact hpt t ht htA
    · obtain ⟨hev, -, hc'⟩ := hsing t ht htA
      exact le_of_tendsto (hc'.tendsto.mono_left nhdsWithin_le_nhds).norm
        (hev.mono fun t' h => hpt t' h.2 h.1)
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment (f := ψ) (f' := ψ') (C := C * ‖y' - y‖)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hbound t (Ico_subset_Icc_self ht)) 1 ⟨zero_le_one, le_rfl⟩
  rw [(hin 1 (h1 ▸ hy')).2.1, (hin 0 (h0 ▸ hy)).2.1, h0, h1, sub_zero, mul_one] at hmvt
  exact hmvt

/-- **The mean value inequality on a convex open set, through generic segments.** If generic
segments are dense in `Ω × Ω` and `B ⊆ Ω` is open and convex, a bound `‖φ'‖ ≤ C` on `A ∩ B`
gives `‖φ y' - φ y‖ ≤ C ‖y' - y‖` for `y, y' ∈ A ∩ B`. -/
theorem norm_sub_le_of_genericSegments {Ω A S B : Set V} (hA : IsOpen A)
    (hgen : Ω ×ˢ Ω ⊆ closure {p : V × V | IsGenericSegment A S p.1 p.2})
    (hB : IsOpen B) (hBc : Convex ℝ B) (hBΩ : B ⊆ Ω)
    {φ : V → F} {φ' : V → V →L[ℝ] F} (hd : ∀ z ∈ A, HasFDerivAt φ (φ' z) z)
    (hφ' : ContinuousOn φ' A)
    (hφS : ∀ s ∈ S, ∃ L, Tendsto φ (𝓝[A] s) (𝓝 L))
    (hφ'S : ∀ s ∈ S, ∃ L, Tendsto φ' (𝓝[A] s) (𝓝 L))
    {C : ℝ} (hC : ∀ z ∈ A ∩ B, ‖φ' z‖ ≤ C) {y y' : V} (hy : y ∈ A ∩ B) (hy' : y' ∈ A ∩ B) :
    ‖φ y' - φ y‖ ≤ C * ‖y' - y‖ := by
  have hmem : (y, y') ∈ closure ((B ×ˢ B) ∩ {p : V × V | IsGenericSegment A S p.1 p.2}) :=
    (hB.prod hB).inter_closure ⟨⟨hy.2, hy'.2⟩, hgen ⟨hBΩ hy.2, hBΩ hy'.2⟩⟩
  have hφc : ∀ z ∈ A, ContinuousAt φ z := fun z hz => (hd z hz).continuousAt
  refine le_of_mem_closure_of_forall_le (u := fun p : V × V => ‖φ p.2 - φ p.1‖)
    (v := fun p : V × V => C * ‖p.2 - p.1‖) hmem ?_ ?_ ?_
  · exact (((hφc y' hy'.1).comp continuousAt_snd).sub
      ((hφc y hy.1).comp continuousAt_fst)).norm
  · exact (continuous_const.mul (continuous_snd.sub continuous_fst).norm).continuousAt
  · rintro ⟨z, z'⟩ ⟨⟨hz, hz'⟩, hg⟩
    exact norm_sub_le_of_isGenericSegment hA hd hφ' hφS hφ'S hg fun t ht htA =>
      hC _ ⟨htA, hBc.add_smul_sub_mem hz hz' ht⟩

omit [NormedSpace ℝ V] [NormedSpace ℝ F] in
/-- A function satisfying a Lipschitz bound on `A` near a point `x` of the closure of `A`, with
values in a complete space, has a limit at `x` within `A`. -/
theorem exists_tendsto_of_norm_sub_le [CompleteSpace F] {A : Set V} {φ : V → F} {x : V}
    (hx : x ∈ closure A) {r C : ℝ} (hr : 0 < r)
    (hL : ∀ y ∈ A ∩ Metric.ball x r, ∀ y' ∈ A ∩ Metric.ball x r,
      ‖φ y' - φ y‖ ≤ C * ‖y' - y‖) :
    ∃ L, Tendsto φ (𝓝[A] x) (𝓝 L) := by
  have hne := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hc : Cauchy (map φ (𝓝[A] x)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    set δ := min r (ε / (2 * (|C| + 1))) with hδ
    have hδ0 : 0 < δ := lt_min hr (by positivity)
    refine ⟨φ '' (A ∩ Metric.ball x δ), ?_, ?_⟩
    · exact mem_map.2 (mem_of_superset (inter_mem_nhdsWithin A (Metric.ball_mem_nhds x hδ0))
        (subset_preimage_image _ _))
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      have hyr : y ∈ A ∩ Metric.ball x r :=
        ⟨hy.1, Metric.ball_subset_ball (min_le_left _ _) hy.2⟩
      have hy'r : y' ∈ A ∩ Metric.ball x r :=
        ⟨hy'.1, Metric.ball_subset_ball (min_le_left _ _) hy'.2⟩
      have h1 := hL y' hy'r y hyr
      have h2 : ‖y - y'‖ < 2 * δ := by
        calc ‖y - y'‖ ≤ ‖y - x‖ + ‖x - y'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < δ + δ := add_lt_add (mem_ball_iff_norm.1 hy.2)
              (by rw [norm_sub_rev]; exact mem_ball_iff_norm.1 hy'.2)
          _ = 2 * δ := by ring
      have h3 : 2 * δ ≤ ε / (|C| + 1) := by
        have : δ ≤ ε / (2 * (|C| + 1)) := min_le_right _ _
        calc 2 * δ ≤ 2 * (ε / (2 * (|C| + 1))) := by linarith
          _ = ε / (|C| + 1) := by field_simp
      rw [dist_eq_norm]
      calc ‖φ y - φ y'‖ ≤ C * ‖y - y'‖ := h1
        _ ≤ |C| * ‖y - y'‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
        _ ≤ |C| * (ε / (|C| + 1)) := mul_le_mul_of_nonneg_left (h2.le.trans h3) (abs_nonneg C)
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg C]
  obtain ⟨L, hL⟩ := CompleteSpace.complete hc
  exact ⟨L, hL⟩

/-- **Limits at all points of `Ω`.** Under the hypotheses of the segment bound, a function whose
derivative is bounded on `A` near a point `x ∈ Ω` has a limit at `x` within `A`. -/
theorem exists_tendsto_of_genericSegments [CompleteSpace F] {Ω A S : Set V} (hΩ : IsOpen Ω)
    (hA : IsOpen A) (hΩA : Ω ⊆ closure A)
    (hgen : Ω ×ˢ Ω ⊆ closure {p : V × V | IsGenericSegment A S p.1 p.2})
    {φ : V → F} {φ' : V → V →L[ℝ] F} (hd : ∀ z ∈ A, HasFDerivAt φ (φ' z) z)
    (hφ' : ContinuousOn φ' A)
    (hφS : ∀ s ∈ S, ∃ L, Tendsto φ (𝓝[A] s) (𝓝 L))
    (hφ'S : ∀ s ∈ S, ∃ L, Tendsto φ' (𝓝[A] s) (𝓝 L))
    {x : V} (hx : x ∈ Ω) {r C : ℝ} (hr : 0 < r)
    (hC : ∀ z ∈ A ∩ Metric.ball x r, ‖φ' z‖ ≤ C) :
    ∃ L, Tendsto φ (𝓝[A] x) (𝓝 L) := by
  obtain ⟨r', hr', hr'Ω⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hρ : 0 < min r r' := lt_min hr hr'
  refine exists_tendsto_of_norm_sub_le (C := C) (hΩA hx) hρ fun y hy y' hy' => ?_
  exact norm_sub_le_of_genericSegments hA hgen Metric.isOpen_ball (convex_ball x _)
    ((Metric.ball_subset_ball (min_le_right _ _)).trans hr'Ω) hd hφ' hφS hφ'S
    (fun z hz => hC z ⟨hz.1, Metric.ball_subset_ball (min_le_left _ _) hz.2⟩) hy hy'

/-- The extension by limits commutes with a continuous map applied to the values. -/
theorem extendFrom_comp_of_continuous {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {A : Set X} {g : X → Y} {e : Y → Z} (he : Continuous e)
    {x : X} (hx : x ∈ closure A) (hg : ∃ L, Tendsto g (𝓝[A] x) (𝓝 L)) :
    extendFrom A (e ∘ g) x = e (extendFrom A g x) := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h1 : Tendsto (e ∘ g) (𝓝[A] x) (𝓝 (e (extendFrom A g x))) :=
    (he.tendsto _).comp (tendsto_extendFrom hg)
  exact tendsto_nhds_unique (tendsto_extendFrom ⟨_, h1⟩) h1

/-- **The `C¹` step.** If `φ` and its derivative `φ'` on `A` have limits within `A` at every
point of `Ω` and of `S`, and generic segments are dense in `Ω × Ω`, then the extension by
limits of `φ` has at every point of `Ω` the derivative given by the extension of `φ'`. -/
theorem hasFDerivAt_extendFrom_of_genericSegments {Ω A S : Set V}
    (hΩ : IsOpen Ω) (hA : IsOpen A) (hΩA : Ω ⊆ closure A)
    (hgen : Ω ×ˢ Ω ⊆ closure {p : V × V | IsGenericSegment A S p.1 p.2})
    {φ : V → F} {φ' : V → V →L[ℝ] F} (hd : ∀ z ∈ A, HasFDerivAt φ (φ' z) z)
    (hφ' : ContinuousOn φ' A)
    (hφΩ : ∀ x ∈ Ω, ∃ L, Tendsto φ (𝓝[A] x) (𝓝 L))
    (hφS : ∀ s ∈ S, ∃ L, Tendsto φ (𝓝[A] s) (𝓝 L))
    (hφ'Ω : ∀ x ∈ Ω, ∃ L, Tendsto φ' (𝓝[A] x) (𝓝 L))
    (hφ'S : ∀ s ∈ S, ∃ L, Tendsto φ' (𝓝[A] s) (𝓝 L))
    {x : V} (hx : x ∈ Ω) :
    HasFDerivAt (extendFrom A φ) (extendFrom A φ' x) x := by
  set L := extendFrom A φ' x with hLdef
  have hΦc : ContinuousOn (extendFrom A φ) Ω := continuousOn_extendFrom hΩA hφΩ
  have hΦ'c : ContinuousOn (extendFrom A φ') Ω := continuousOn_extendFrom hΩA hφ'Ω
  have hφc : ContinuousOn φ A := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hΦ'c.continuousAt (hΩ.mem_nhds hx)).eventually (Metric.closedBall_mem_nhds L hc))
  obtain ⟨r', hr', hr'Ω⟩ := Metric.isOpen_iff.1 hΩ x hx
  set B := Metric.ball x (min r r') with hB
  have hρ : 0 < min r r' := lt_min hr hr'
  have hBΩ : B ⊆ Ω := (Metric.ball_subset_ball (min_le_right _ _)).trans hr'Ω
  -- the bound for `φ - L` on `A ∩ B`
  have hχ : ∀ y ∈ A ∩ B, ∀ y' ∈ A ∩ B,
      ‖(φ y' - L y') - (φ y - L y)‖ ≤ c * ‖y' - y‖ := by
    intro y hy y' hy'
    refine norm_sub_le_of_genericSegments (φ := fun z => φ z - L z) (φ' := fun z => φ' z - L)
      hA hgen Metric.isOpen_ball (convex_ball x _) hBΩ
      (fun z hz => (hd z hz).sub L.hasFDerivAt) (hφ'.sub continuousOn_const)
      (fun s hs => ?_) (fun s hs => ?_) (fun z hz => ?_) hy hy'
    · obtain ⟨M, hM⟩ := hφS s hs
      exact ⟨M - L s, hM.sub ((L.continuous.tendsto s).mono_left nhdsWithin_le_nhds)⟩
    · obtain ⟨M, hM⟩ := hφ'S s hs
      exact ⟨M - L, hM.sub tendsto_const_nhds⟩
    · have hz' := hball z (Metric.ball_subset_ball (min_le_left _ _) hz.2)
      rw [extendFrom_extends hφ' z hz.1, dist_eq_norm] at hz'
      exact hz'
  -- passage to the extension
  have hBcl : B ⊆ closure (A ∩ B) := fun z hz => by
    rw [inter_comm]
    exact Metric.isOpen_ball.inter_closure ⟨hz, hΩA (hBΩ hz)⟩
  have hΦcB : ∀ z ∈ B, ContinuousAt (extendFrom A φ) z := fun z hz =>
    hΦc.continuousAt (hΩ.mem_nhds (hBΩ hz))
  have hxB : x ∈ B := Metric.mem_ball_self hρ
  filter_upwards [Metric.ball_mem_nhds x hρ] with y hy
  have hmem : (x, y) ∈ closure ((A ∩ B) ×ˢ (A ∩ B)) := by
    rw [closure_prod_eq]
    exact ⟨hBcl hxB, hBcl hy⟩
  have hu : ContinuousAt (fun p : V × V =>
      ‖(extendFrom A φ p.2 - L p.2) - (extendFrom A φ p.1 - L p.1)‖) (x, y) := by
    have h2 : ContinuousAt (fun p : V × V => extendFrom A φ p.2) (x, y) := by
      exact ContinuousAt.comp (x := (x, y)) (f := Prod.snd) (hΦcB y hy) continuousAt_snd
    have h1 : ContinuousAt (fun p : V × V => extendFrom A φ p.1) (x, y) := by
      exact ContinuousAt.comp (x := (x, y)) (f := Prod.fst) (hΦcB x hxB) continuousAt_fst
    exact ((h2.sub (L.continuous.continuousAt.comp continuousAt_snd)).sub
      (h1.sub (L.continuous.continuousAt.comp continuousAt_fst))).norm
  have key := le_of_mem_closure_of_forall_le
    (u := fun p : V × V => ‖(extendFrom A φ p.2 - L p.2) - (extendFrom A φ p.1 - L p.1)‖)
    (v := fun p : V × V => c * ‖p.2 - p.1‖) hmem hu
    (continuous_const.mul (continuous_snd.sub continuous_fst).norm).continuousAt
    (by
      rintro ⟨z, z'⟩ ⟨hz, hz'⟩
      simp only
      rw [extendFrom_extends hφc z hz.1, extendFrom_extends hφc z' hz'.1]
      exact hχ z hz z' hz')
  simp only at key
  rw [map_sub]
  convert key using 2
  abel

/-- **Smooth extension through generic segments.** Let `A` be open, dense in the open set `Ω`,
with generic segments dense in `Ω × Ω`. Let `h` be smooth on `A`, with every derivative bounded
on `A` near every point of `Ω` and having a limit within `A` at every point of `S`. Then the
extension by limits of `h` is smooth on `Ω`. -/
theorem contDiffOn_extendFrom_of_genericSegments [CompleteSpace F] {Ω A S : Set V}
    (hΩ : IsOpen Ω) (hA : IsOpen A) (hΩA : Ω ⊆ closure A)
    (hgen : Ω ×ˢ Ω ⊆ closure {p : V × V | IsGenericSegment A S p.1 p.2})
    {h : V → F} (hh : ContDiffOn ℝ ∞ h A)
    (hbd : ∀ k : ℕ, ∀ x ∈ Ω, ∃ r > 0, ∃ C, ∀ z ∈ A ∩ Metric.ball x r,
      ‖iteratedFDeriv ℝ k h z‖ ≤ C)
    (hS : ∀ k : ℕ, ∀ s ∈ S, ∃ L, Tendsto (iteratedFDeriv ℝ k h) (𝓝[A] s) (𝓝 L)) :
    ContDiffOn ℝ ∞ (extendFrom A h) Ω := by
  have hlt : ∀ k : ℕ, (k : WithTop ℕ∞) < ∞ := fun k =>
    WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k)
  have hdk : ∀ k : ℕ, ∀ z ∈ A, HasFDerivAt (iteratedFDeriv ℝ k h)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => V) F
        (iteratedFDeriv ℝ (k + 1) h z)) z := by
    intro k z hz
    have hdiff : DifferentiableOn ℝ (iteratedFDeriv ℝ k h) A :=
      (hh.differentiableOn_iteratedFDerivWithin (m := k) (hlt k) hA.uniqueDiffOn).congr
        (fun z hz => (iteratedFDerivWithin_of_isOpen k hA hz).symm)
    exact ((hdiff z hz).differentiableAt (hA.mem_nhds hz)).hasFDerivAt
  have hck : ∀ k : ℕ, ContinuousOn (iteratedFDeriv ℝ k h) A := fun k =>
    (hh.continuousOn_iteratedFDerivWithin (m := k) (hlt k).le hA.uniqueDiffOn).congr
      (fun z hz => (iteratedFDerivWithin_of_isOpen k hA hz).symm)
  have hck' : ∀ k : ℕ, ContinuousOn (fun z => continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => V) F (iteratedFDeriv ℝ (k + 1) h z)) A := fun k =>
    (LinearIsometryEquiv.continuous _).comp_continuousOn (hck (k + 1))
  have hS' : ∀ k : ℕ, ∀ s ∈ S, ∃ L, Tendsto (fun z => continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => V) F (iteratedFDeriv ℝ (k + 1) h z)) (𝓝[A] s) (𝓝 L) := by
    intro k s hs
    obtain ⟨M, hM⟩ := hS (k + 1) s hs
    exact ⟨_, ((LinearIsometryEquiv.continuous _).tendsto M).comp hM⟩
  have hΩlim : ∀ k : ℕ, ∀ x ∈ Ω, ∃ L, Tendsto (iteratedFDeriv ℝ k h) (𝓝[A] x) (𝓝 L) := by
    intro k x hx
    obtain ⟨r, hr, C, hC⟩ := hbd (k + 1) x hx
    exact exists_tendsto_of_genericSegments hΩ hA hΩA hgen (hdk k) (hck' k) (hS k) (hS' k) hx hr
      (fun z hz => by rw [LinearIsometryEquiv.norm_map]; exact hC z hz)
  have hΩlim' : ∀ k : ℕ, ∀ x ∈ Ω, ∃ L, Tendsto (fun z => continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => V) F (iteratedFDeriv ℝ (k + 1) h z)) (𝓝[A] x) (𝓝 L) := by
    intro k x hx
    obtain ⟨M, hM⟩ := hΩlim (k + 1) x hx
    exact ⟨_, ((LinearIsometryEquiv.continuous _).tendsto M).comp hM⟩
  refine HasFTaylorSeriesUpToOn.contDiffOn (n := ⊤)
    (f' := fun x m => extendFrom A (iteratedFDeriv ℝ m h) x) ⟨?_, ?_, ?_⟩
  · intro x hx
    have heq : h = (continuousMultilinearCurryFin0 ℝ V F) ∘ iteratedFDeriv ℝ 0 h := by
      funext z
      simp [iteratedFDeriv_zero_eq_comp]
    have := extendFrom_comp_of_continuous (A := A) (LinearIsometryEquiv.continuous
      (continuousMultilinearCurryFin0 ℝ V F)) (hΩA hx) (hΩlim 0 x hx)
    rw [← heq] at this
    rw [this]
    rfl
  · intro m _ x hx
    have := hasFDerivAt_extendFrom_of_genericSegments hΩ hA hΩA hgen (hdk m) (hck' m)
      (hΩlim m) (hS m) (hΩlim' m) (hS' m) hx
    have heq := extendFrom_comp_of_continuous (A := A) (g := iteratedFDeriv ℝ (m + 1) h)
      (LinearIsometryEquiv.continuous
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => V) F))
      (hΩA hx) (hΩlim (m + 1) x hx)
    rw [show (fun z => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => V) F
      (iteratedFDeriv ℝ (m + 1) h z)) = (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => V) F) ∘ iteratedFDeriv ℝ (m + 1) h from rfl, heq] at this
    exact this.hasFDerivWithinAt
  · intro m _
    exact continuousOn_extendFrom hΩA (hΩlim m)

end Segments

section Hyperplanes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A nonempty open set of a finite-dimensional real normed space is not covered by finitely many
hyperplanes `ℓ i = 0` with `ℓ i ≠ 0`. -/
theorem exists_mem_forall_ne_zero {ι : Type*} [Finite ι] {U : Set V} (hU : IsOpen U)
    (hne : U.Nonempty) (ℓ : ι → V →L[ℝ] ℝ) (hℓ : ∀ i, ℓ i ≠ 0) :
    ∃ z ∈ U, ∀ i, ℓ i z ≠ 0 := by
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have hnull : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure V)
      (⋃ i, (LinearMap.ker (ℓ i : V →ₗ[ℝ] ℝ) : Set V)) = 0 := by
    refine MeasureTheory.measure_iUnion_null fun i => ?_
    refine MeasureTheory.Measure.addHaar_submodule _ _ fun htop => hℓ i ?_
    ext v
    have : v ∈ LinearMap.ker (ℓ i : V →ₗ[ℝ] ℝ) := htop ▸ Submodule.mem_top
    simpa using this
  by_contra hcon
  push Not at hcon
  have hsub : U ⊆ ⋃ i, (LinearMap.ker (ℓ i : V →ₗ[ℝ] ℝ) : Set V) := fun z hz => by
    obtain ⟨i, hi⟩ := hcon z hz
    exact mem_iUnion.2 ⟨i, by simpa using hi⟩
  exact hU.measure_ne_zero _ hne (MeasureTheory.measure_mono_null hsub hnull)

/-- The points off finitely many hyperplanes are dense in every open set. -/
theorem subset_closure_forall_ne_zero {ι : Type*} [Finite ι] {U : Set V} (hU : IsOpen U)
    (ℓ : ι → V →L[ℝ] ℝ) (hℓ : ∀ i, ℓ i ≠ 0) :
    U ⊆ closure {z | z ∈ U ∧ ∀ i, ℓ i z ≠ 0} := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z, hz, hzℓ⟩ := exists_mem_forall_ne_zero (hU.inter Metric.isOpen_ball)
    ⟨x, hx, Metric.mem_ball_self hε⟩ ℓ hℓ
  exact ⟨z, ⟨hz.1, hzℓ⟩, by rw [dist_comm]; exact hz.2⟩

omit [FiniteDimensional ℝ V] in
/-- The values of a linear functional along a segment. -/
theorem map_add_smul_sub (ℓ : V →L[ℝ] ℝ) (y y' : V) (t : ℝ) :
    ℓ (y + t • (y' - y)) = ℓ y + t * (ℓ y' - ℓ y) := by
  simp [map_add, map_smul, map_sub, smul_eq_mul]

omit [FiniteDimensional ℝ V] in
/-- A segment starting off a hyperplane meets it at most once. -/
theorem subsingleton_segment_hyperplane (ℓ : V →L[ℝ] ℝ) {y : V} (hy : ℓ y ≠ 0) (y' : V) :
    {t : ℝ | ℓ (y + t • (y' - y)) = 0}.Subsingleton := by
  intro t₁ h₁ t₂ h₂
  simp only [mem_ofPred_eq, map_add_smul_sub] at h₁ h₂
  by_cases hd : ℓ y' - ℓ y = 0
  · rw [hd, mul_zero, add_zero] at h₁
    exact absurd h₁ hy
  · exact mul_right_cancel₀ hd (by linarith)

/-- **Generic segments for a hyperplane arrangement.** Let `Ω` be open and convex, and let the
singular set `Ω \ A` lie in finitely many hyperplanes `ℓ i = 0`, with `A` containing the points
of `Ω` off them. Let the singular points outside finitely many codimension-two subspaces
`f j = g j = 0` (`f j`, `g j` linearly independent) be good (in `S`). Then generic segments are
dense in `Ω × Ω`. -/
theorem subset_closure_genericSegments_of_hyperplanes {ι κ : Type*} [Finite ι] [Finite κ]
    {Ω A S : Set V} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (ℓ : ι → V →L[ℝ] ℝ) (hℓ : ∀ i, ℓ i ≠ 0)
    (f g : κ → V →L[ℝ] ℝ) (hfg : ∀ j (a b : ℝ), a • f j + b • g j = 0 → a = 0 ∧ b = 0)
    (hA : ∀ z ∈ Ω, (∀ i, ℓ i z ≠ 0) → z ∈ A)
    (hZ : ∀ z ∈ Ω, z ∉ A → ∃ i, ℓ i z = 0)
    (hS : ∀ z ∈ Ω, z ∉ A → (∀ j, f j z ≠ 0 ∨ g j z ≠ 0) → z ∈ S) :
    Ω ×ˢ Ω ⊆ closure {p : V × V | IsGenericSegment A S p.1 p.2} := by
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hf0 : ∀ j, f j ≠ 0 := fun j hj => by
    have := (hfg j 1 0 (by simp [hj])).1
    exact one_ne_zero this
  -- the first endpoint
  obtain ⟨y, ⟨hyΩ, hyp⟩, hyℓ⟩ := exists_mem_forall_ne_zero (hΩ.inter Metric.isOpen_ball)
    ⟨p, hp, Metric.mem_ball_self hε⟩ (Sum.elim ℓ f) (by rintro (i | j) <;> simp [hℓ, hf0])
  -- the second endpoint, off the hyperplanes `ψ j = 0` spanned by `y` and `f j = g j = 0`
  set ψ : κ → V →L[ℝ] ℝ := fun j => g j y • f j - f j y • g j with hψ
  have hψ0 : ∀ j, ψ j ≠ 0 := fun j hj => by
    have h := (hfg j (g j y) (-(f j y)) (by
      convert hj using 1
      ext v
      show g j y * f j v + -(f j y) * g j v = g j y * f j v - f j y * g j v
      ring)).2
    exact hyℓ (Sum.inr j) (by simpa using h)
  obtain ⟨y', ⟨hy'Ω, hy'q⟩, hy'ℓ⟩ := exists_mem_forall_ne_zero (hΩ.inter Metric.isOpen_ball)
    ⟨q, hq, Metric.mem_ball_self hε⟩ (Sum.elim ℓ ψ) (by rintro (i | j) <;> simp [hℓ, hψ0])
  refine ⟨(y, y'), ?_, ?_⟩
  · have hyA : y ∈ A := hA y hyΩ fun i => hyℓ (Sum.inl i)
    have hy'A : y' ∈ A := hA y' hy'Ω fun i => hy'ℓ (Sum.inl i)
    refine ⟨hyA, hy'A, ?_, ?_⟩
    · refine (Set.finite_iUnion fun i =>
        (subsingleton_segment_hyperplane (ℓ i) (hyℓ (Sum.inl i)) y').finite).subset ?_
      rintro t ⟨ht, htA⟩
      obtain ⟨i, hi⟩ := hZ _ (hΩc.add_smul_sub_mem hyΩ hy'Ω ht) htA
      exact mem_iUnion.2 ⟨i, hi⟩
    · intro t ht htA
      refine hS _ (hΩc.add_smul_sub_mem hyΩ hy'Ω ht) htA fun j => ?_
      by_contra hcon
      push Not at hcon
      have h1 : ψ j (y + t • (y' - y)) = 0 := by
        show g j y * f j (y + t • (y' - y)) - f j y * g j (y + t • (y' - y)) = 0
        rw [hcon.1, hcon.2]
        ring
      rw [map_add_smul_sub] at h1
      have h2 : ψ j y = 0 := by
        show g j y * f j y - f j y * g j y = 0
        ring
      rw [h2, zero_add, sub_zero] at h1
      rcases mul_eq_zero.1 h1 with h | h
      · subst h
        apply hyℓ (Sum.inr j)
        simpa using hcon.1
      · exact hy'ℓ (Sum.inr j) h
  · rw [Prod.dist_eq]
    exact max_lt (by rw [dist_comm]; exact hyp) (by rw [dist_comm]; exact hy'q)

end Hyperplanes

section Sides

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Limits at a hyperplane from the two sides.** Near `s`, let `A` be the complement of the
hyperplane `ℓ = ℓ s`, and let `φ` have derivative `φ'` bounded on `A` near `s`. Then `φ` has a
limit at `s` from each side; if, for a direction `T` with `ℓ T > 0`, the one-sided limits of
`t ↦ φ (s + t T)` at `0` agree, then `φ` has a limit at `s` within `A`. -/
theorem exists_tendsto_of_sides [CompleteSpace F] {A : Set V} {φ : V → F}
    {φ' : V → V →L[ℝ] F} (hd : ∀ z ∈ A, HasFDerivAt φ (φ' z) z) {s : V} {r C : ℝ}
    (hr : 0 < r) (ℓ : V →L[ℝ] ℝ)
    (hAs : ∀ z ∈ Metric.ball s r, ℓ z ≠ ℓ s → z ∈ A)
    (hAs' : ∀ z ∈ Metric.ball s r, z ∈ A → ℓ z ≠ ℓ s)
    (hC : ∀ z ∈ A ∩ Metric.ball s r, ‖φ' z‖ ≤ C) {T : V} (hT : 0 < ℓ T)
    (hjump : ∀ L₁ L₂, Tendsto (fun t : ℝ => φ (s + t • T)) (𝓝[>] 0) (𝓝 L₁) →
      Tendsto (fun t : ℝ => φ (s + t • T)) (𝓝[<] 0) (𝓝 L₂) → L₁ = L₂) :
    ∃ L, Tendsto φ (𝓝[A] s) (𝓝 L) := by
  set B₁ := Metric.ball s r ∩ {z | ℓ s < ℓ z} with hB₁
  set B₂ := Metric.ball s r ∩ {z | ℓ z < ℓ s} with hB₂
  have hB₁c : Convex ℝ B₁ := (convex_ball s r).inter (convex_halfSpace_gt ℓ.isLinear _)
  have hB₂c : Convex ℝ B₂ := (convex_ball s r).inter (convex_halfSpace_lt ℓ.isLinear _)
  have hB₁A : B₁ ⊆ A := fun z hz => hAs z hz.1 (ne_of_gt hz.2)
  have hB₂A : B₂ ⊆ A := fun z hz => hAs z hz.1 (ne_of_lt hz.2)
  -- the curve `t ↦ s + t T` enters the two sides
  have hcurve : Tendsto (fun t : ℝ => s + t • T) (𝓝 0) (𝓝 s) := by
    have : Continuous (fun t : ℝ => s + t • T) := continuous_const.add (continuous_id.smul continuous_const)
    simpa using this.tendsto 0
  have hball : ∀ᶠ t in 𝓝 (0 : ℝ), s + t • T ∈ Metric.ball s r :=
    hcurve (Metric.ball_mem_nhds s hr)
  have hℓc : ∀ t : ℝ, ℓ (s + t • T) = ℓ s + t * ℓ T := fun t => by simp [smul_eq_mul]
  have h₁ : Tendsto (fun t : ℝ => s + t • T) (𝓝[>] 0) (𝓝[B₁] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hcurve.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with t ht ht'
    refine ⟨ht, ?_⟩
    show ℓ s < ℓ (s + t • T)
    rw [hℓc]
    have : 0 < t * ℓ T := mul_pos ht' hT
    linarith
  have h₂ : Tendsto (fun t : ℝ => s + t • T) (𝓝[<] 0) (𝓝[B₂] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hcurve.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with t ht ht'
    refine ⟨ht, ?_⟩
    show ℓ (s + t • T) < ℓ s
    rw [hℓc]
    have : t * ℓ T < 0 := mul_neg_of_neg_of_pos ht' hT
    linarith
  -- the limits from the two sides
  have hside : ∀ B : Set V, B ⊆ A → Convex ℝ B → B ⊆ Metric.ball s r → s ∈ closure B →
      ∃ L, Tendsto φ (𝓝[B] s) (𝓝 L) := by
    intro B hBA hBc hBr hsB
    refine exists_tendsto_of_norm_sub_le (C := C) hsB hr fun y hy y' hy' => ?_
    exact hBc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hd z (hBA hz)).hasFDerivWithinAt)
      (fun z hz => hC z ⟨hBA hz, hBr hz⟩) hy.1 hy'.1
  have hs₁ : s ∈ closure B₁ :=
    mem_closure_of_tendsto (h₁.mono_right nhdsWithin_le_nhds)
      (tendsto_nhdsWithin_iff.1 h₁).2
  have hs₂ : s ∈ closure B₂ :=
    mem_closure_of_tendsto (h₂.mono_right nhdsWithin_le_nhds)
      (tendsto_nhdsWithin_iff.1 h₂).2
  obtain ⟨L₁, hL₁⟩ := hside B₁ hB₁A hB₁c inter_subset_left hs₁
  obtain ⟨L₂, hL₂⟩ := hside B₂ hB₂A hB₂c inter_subset_left hs₂
  have heq : L₁ = L₂ := hjump L₁ L₂ (hL₁.comp h₁) (hL₂.comp h₂)
  refine ⟨L₁, ?_⟩
  have hle : 𝓝[A] s ≤ 𝓝[B₁ ∪ B₂] s := by
    rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hr))]
    refine nhdsWithin_mono _ fun z hz => ?_
    rcases lt_or_gt_of_ne (hAs' z hz.2 hz.1) with h | h
    · exact Or.inr ⟨hz.2, h⟩
    · exact Or.inl ⟨hz.2, h⟩
  refine Tendsto.mono_left ?_ hle
  rw [nhdsWithin_union]
  exact hL₁.sup (heq ▸ hL₂)

end Sides

end Langlands.Analysis
