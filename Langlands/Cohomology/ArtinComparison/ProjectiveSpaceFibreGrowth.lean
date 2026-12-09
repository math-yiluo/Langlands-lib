import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceChartPoints
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceFibrePolynomials

/-! # Functions on the fibres of complex projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Filter Topology
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison.TwistFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

section Sections

variable {n : ℕ} (Y : Over (Spec (.of ℂ)))

/-- The constant functions on `Y`. -/
abbrev constants : ℂ →+* Γ(Y.left, ⊤) := Y.hom.appTop.hom.comp scalarsToΓ

/-- The section `Y ⟶ ℙⁿ_Y` with constant homogeneous coordinates `w`, read in the chart of
`X i`. -/
def constantSection (i : Fin (n + 1)) (w : Fin (n + 1) → ℂ) (hw : w i ≠ 0) :
    Y ⟶ complexProjectiveSpace n Y :=
  Over.homMk (U := Y) (V := complexProjectiveSpace n Y)
    (chartMap i (𝟙 Y.left) ((constants Y).comp (chartEval i w (Ne.isUnit hw)))) (by
      change chartMap _ _ _ ≫ pullback.fst _ _ ≫ Y.hom = _
      rw [chartMap_fst_assoc, Category.id_comp])

theorem pointLeft_comp_hom (y : complexPoints Y) : pointLeft y ≫ Y.hom = 𝟙 _ := by
  rw [Over.w (show ringTest ℂ ℂ ⟶ Y from y)]
  change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

theorem constantSection_apply (i : Fin (n + 1)) (w : Fin (n + 1) → ℂ) (hw : w i ≠ 0)
    (y : complexPoints Y) :
    (schemePointTopCatFunctor ℂ ℂ).map (constantSection Y i w hw) y = chartPoint Y i y w hw := by
  apply Over.OverMorphism.ext
  change pointLeft y ≫ chartMap i _ _ = chartMap i (pointLeft y) _
  rw [comp_chartMap, Category.comp_id]
  congr 1
  rw [← RingHom.comp_assoc, chartEval_comp, chartEval_comp]
  apply chartEval_congr
  funext l
  simp only [Function.comp_apply]
  have h := congrArg (fun f : Spec (.of ℂ) ⟶ Spec (.of ℂ) ↦ f.appTop (scalarsToΓ (w l)))
    (pointLeft_comp_hom Y y)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
  exact h.trans (by simp)

/-- Holomorphic functions on `ℙⁿ_Y(ℂ)` restrict to holomorphic functions along the constant
sections. -/
theorem isComplexAnalyticAt_comp_chartPoint (i : Fin (n + 1)) (w : Fin (n + 1) → ℂ)
    (hw : w i ≠ 0) {g : complexPoints (complexProjectiveSpace n Y) → ℂ} {y : complexPoints Y}
    (hg : IsComplexAnalyticAt g (chartPoint Y i y w hw)) :
    IsComplexAnalyticAt (fun y' ↦ g (chartPoint Y i y' w hw)) y := by
  have h := IsComplexAnalyticAt.pullback (constantSection Y i w hw) (x := y)
    (by rwa [constantSection_apply])
  convert h using 1
  funext y'
  simp only [Function.comp_apply, constantSection_apply]

/-- A chart point is the fibre point of its dehomogenized coordinates. -/
theorem chartPoint_eq_fibrePoint (i : Fin (n + 1)) (y : complexPoints Y) (w : Fin (n + 1) → ℂ)
    (hw : w i ≠ 0) :
    chartPoint Y i y w hw = fibrePoint Y i y (fun j ↦ w (i.succAbove j) / w i) := by
  have hv : Fin.insertNth i (1 : ℂ) (fun j ↦ w (i.succAbove j) / w i) = (w i)⁻¹ • w := by
    funext l
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j, rfl⟩
    · simp [hw]
    · simp [div_eq_inv_mul]
  rw [fibrePoint, chartPoint_congr Y i y hv _ (by simp [hw]), chartPoint_smul Y i y w hw]

end Sections

section Extension

variable {Z : Over (Spec (.of ℂ))} {W : TopologicalSpace.Opens (complexPoints Z)}

open Classical in
/-- A holomorphic function on an open set of complex points, extended by zero. -/
def extendSection (g : complexHolomorphicSections Z W) : complexPoints Z → ℂ :=
  fun p ↦ if h : p ∈ W then g.1 ⟨p, h⟩ else 0

theorem extendSection_apply (g : complexHolomorphicSections Z W) (p : W) :
    extendSection g p = g.1 p := by
  simp [extendSection]

theorem isComplexAnalyticAt_extendSection (g : complexHolomorphicSections Z W)
    {p : complexPoints Z} (hp : p ∈ W) : IsComplexAnalyticAt (extendSection g) p := by
  obtain ⟨g', hg', he⟩ := g.2 ⟨p, hp⟩
  apply hg'.congr
  filter_upwards [he, W.isOpen.mem_nhds hp] with z hz hzW
  exact (hz hzW).symm.trans (extendSection_apply g ⟨z, hzW⟩).symm

theorem isComplexAnalyticAt_finset_sum {ι : Type} (s : Finset ι)
    {F : ι → complexPoints Z → ℂ} {p : complexPoints Z}
    (hF : ∀ t ∈ s, IsComplexAnalyticAt (F t) p) :
    IsComplexAnalyticAt (fun q ↦ ∑ t ∈ s, F t q) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isComplexAnalyticAt_const (Y := Z) (y := p) 0
  | insert a s ha ih =>
    have h := (hF a (Finset.mem_insert_self a s)).add
      (ih fun t ht ↦ hF t (Finset.mem_insert_of_mem ht))
    convert h using 1
    funext q
    rw [Finset.sum_insert ha]
    rfl

end Extension

section Vanishing

theorem eq_zero_of_continuous_of_ne_zero {m : ℕ} {φ : (Fin m → ℂ) → ℂ} (hφ : Continuous φ)
    (j : Fin m) (h : ∀ z, z j ≠ 0 → φ z = 0) (z : Fin m → ℂ) : φ z = 0 := by
  by_cases hz : z j ≠ 0
  · exact h z hz
  replace hz : z j = 0 := not_not.mp hz
  let ψ : ℂ → ℂ := fun ε ↦ φ (Function.update z j ε)
  have hψ : Continuous ψ := hφ.comp (continuous_const.update j continuous_id)
  have hev : ψ =ᶠ[𝓝[≠] 0] fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h _ (by simpa using hε)
  have hlim : Tendsto ψ (𝓝[≠] 0) (𝓝 (ψ 0)) := hψ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : ψ 0 = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  simpa [ψ, ← hz] using h0

end Vanishing

section Growth

variable {n : ℕ} (D : ℕ) (Y : Over (Spec (.of ℂ)))

/-- A family of functions `G k` on `ℙⁿ_Y(ℂ)`, one for each standard chart, such that each `G k` is
complex analytic, as a germ on the ambient space `ℙⁿ_Y(ℂ)`, at every fibre point of the chart of
`X k` over `y`, and which are related by the transition functions `(w k / w 0) ^ D` of `𝒪(D)`, has
a fibre function in the chart of `X 0` of polynomial growth of degree `D`. -/
theorem exists_growth_bound (G : Fin (n + 1) → complexPoints (complexProjectiveSpace n Y) → ℂ)
    (y : complexPoints Y)
    (hhol : ∀ k z, IsComplexAnalyticAt (G k) (fibrePoint Y k y z))
    (htrans : ∀ (k : Fin (n + 1)) (w : Fin (n + 1) → ℂ) (h0 : w 0 ≠ 0), w k ≠ 0 →
      G 0 (chartPoint Y 0 y w h0) = G k (chartPoint Y 0 y w h0) * (w k / w 0) ^ D) :
    ∃ C : ℝ, ∀ z : Fin n → ℂ, ‖G 0 (fibrePoint Y 0 y z)‖ ≤ C * max 1 ‖z‖ ^ D := by
  have hcont (k : Fin (n + 1)) : Continuous fun z ↦ G k (fibrePoint Y k y z) :=
    continuous_iff_continuousAt.2 fun z ↦ (analyticAt_fibrePoint Y k y (hhol k z)).continuousAt
  have hb (k : Fin (n + 1)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ Metric.closedBall (0 : Fin n → ℂ) 1, ‖G k (fibrePoint Y k y z)‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin n → ℂ) 1).exists_bound_of_continuousOn
      (hcont k).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩
  choose C hC₀ hC using hb
  refine ⟨∑ k, C k, fun z ↦ ?_⟩
  set w : Fin (n + 1) → ℂ := Fin.insertNth 0 1 z with hw
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun l ↦ ‖w l‖) Finset.univ_nonempty
  have hw0 : w 0 = 1 := by simp [w]
  have hwk1 : 1 ≤ ‖w k‖ := by simpa [hw0] using hk 0 (Finset.mem_univ _)
  have hwk : w k ≠ 0 := by
    intro h
    rw [h, norm_zero] at hwk1
    linarith
  have hP : fibrePoint Y 0 y z = fibrePoint Y k y (fun j ↦ w (k.succAbove j) / w k) := by
    rw [fibrePoint, chartPoint_eq Y 0 k y w _ hwk, chartPoint_eq_fibrePoint]
  have hz' : (fun j ↦ w (k.succAbove j) / w k) ∈ Metric.closedBall (0 : Fin n → ℂ) 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [norm_div, div_le_one (zero_lt_one.trans_le hwk1)]
    exact hk _ (Finset.mem_univ _)
  have hwkz : ‖w k‖ ≤ max 1 ‖z‖ := by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · simp [hw0]
    · simp only [w, Fin.insertNth_zero', Fin.cons_succ]
      exact (norm_le_pi_norm z j).trans (le_max_right _ _)
  have ht := htrans k w (by simp [hw0]) hwk
  have hq : (w k / w 0) ^ D = w k ^ D := by rw [hw0, div_one]
  rw [hq] at ht
  change ‖G 0 (chartPoint Y 0 y w _)‖ ≤ _
  rw [ht, norm_mul, norm_pow]
  have hGk : ‖G k (chartPoint Y 0 y w (by simp [hw0]))‖ ≤ C k := by
    have := hC k _ hz'
    rwa [← hP] at this
  calc ‖G k (chartPoint Y 0 y w _)‖ * ‖w k‖ ^ D ≤ C k * ‖w k‖ ^ D :=
        mul_le_mul_of_nonneg_right hGk (by positivity)
    _ ≤ (∑ k, C k) * max 1 ‖z‖ ^ D := by
        apply mul_le_mul (Finset.single_le_sum (fun l _ ↦ hC₀ l) (Finset.mem_univ k))
          (pow_le_pow_left₀ (norm_nonneg _) hwkz D) (by positivity)
        exact Finset.sum_nonneg fun l _ ↦ hC₀ l

/-- Suppose each `G k` is complex analytic, as a germ on the ambient space `ℙⁿ_Y(ℂ)`, at every
fibre point of the chart of `X k` over every `y ∈ V`, and the transition relation holds over `V`.
Then the fibre function in the chart of `X 0` is the dehomogenization of a form of degree `D` whose
coefficients are holomorphic functions on `V`. Ambient analyticity is used twice: restricted to the
affine fibre charts it gives the entire functions for the growth bound, and pulled back along the
constant sections through the grid points it gives the holomorphic functions on `V` from which
the coefficients are assembled. -/
theorem exists_fibreCoefficients (V : TopologicalSpace.Opens (complexPoints Y))
    (G : Fin (n + 1) → complexPoints (complexProjectiveSpace n Y) → ℂ)
    (hhol : ∀ k (y : complexPoints Y), y ∈ V → ∀ z, IsComplexAnalyticAt (G k) (fibrePoint Y k y z))
    (htrans : ∀ k (y : complexPoints Y), y ∈ V → ∀ (w : Fin (n + 1) → ℂ) (h0 : w 0 ≠ 0),
      w k ≠ 0 → G 0 (chartPoint Y 0 y w h0) = G k (chartPoint Y 0 y w h0) * (w k / w 0) ^ D) :
    ∃ f : FibreExponent n D → complexHolomorphicSections Y V, ∀ (y : V) (z : Fin n → ℂ),
      G 0 (fibrePoint Y 0 y z) =
        ∑ α, (f α).1 y * ∏ l, (Fin.insertNth 0 (1 : ℂ) z : Fin (n + 1) → ℂ) l ^ α.1 l := by
  have hpoly : ∀ y ∈ V, ∃ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ D ∧
      ∀ z, MvPolynomial.eval z p = G 0 (fibrePoint Y 0 y z) := by
    intro y hy
    obtain ⟨C, hC⟩ := exists_growth_bound D Y G y (fun k ↦ hhol k y hy) (fun k ↦ htrans k y hy)
    exact exists_mvPolynomial_totalDegree_le_of_growth
      (fun z ↦ analyticAt_fibrePoint Y 0 y (hhol 0 y hy z)) hC
  choose c hc using fun α : FibreExponent n D ↦
    exists_coeff_eq_sum_eval_gridPoint n D (tailExponent α)
  let F : FibreExponent n D → complexPoints Y → ℂ := fun α y ↦
    ∑ t, c α t * G 0 (fibrePoint Y 0 y (gridPoint t))
  have hF : ∀ α (y : complexPoints Y), y ∈ V → IsComplexAnalyticAt (F α) y := by
    intro α y hy
    apply isComplexAnalyticAt_finset_sum
    intro t _
    exact (isComplexAnalyticAt_const (c α t)).mul
      (isComplexAnalyticAt_comp_chartPoint Y 0 (Fin.insertNth 0 1 (gridPoint t)) (by simp)
        (hhol 0 y hy (gridPoint t)))
  refine ⟨fun α ↦ ⟨fun y ↦ F α y.1, fun y ↦ ⟨F α, hF α y.1 y.2,
    Eventually.of_forall fun _ _ ↦ rfl⟩⟩, fun y z ↦ ?_⟩
  obtain ⟨p, hpd, hp⟩ := hpoly y.1 y.2
  rw [← hp z, eval_eq_sum_fibreExponent hpd z]
  apply Finset.sum_congr rfl
  intro α _
  congr 1
  change _ = ∑ t, c α t * G 0 (fibrePoint Y 0 y.1 (gridPoint t))
  rw [hc α p hpd]
  simp only [hp]

/-- Under the hypotheses of `exists_fibreCoefficients`, if the fibre functions in the chart of
`X 0` vanish, so do the fibre functions in all charts. -/
theorem fibre_eq_zero (V : TopologicalSpace.Opens (complexPoints Y))
    (H : Fin (n + 1) → complexPoints (complexProjectiveSpace n Y) → ℂ)
    (hhol : ∀ k (y : complexPoints Y), y ∈ V → ∀ z, IsComplexAnalyticAt (H k) (fibrePoint Y k y z))
    (htrans : ∀ k (y : complexPoints Y), y ∈ V → ∀ (w : Fin (n + 1) → ℂ) (h0 : w 0 ≠ 0),
      w k ≠ 0 → H 0 (chartPoint Y 0 y w h0) = H k (chartPoint Y 0 y w h0) * (w k / w 0) ^ D)
    (h0 : ∀ y ∈ V, ∀ z, H 0 (fibrePoint Y 0 y z) = 0) (k : Fin (n + 1)) (y : complexPoints Y)
    (hy : y ∈ V) (z : Fin n → ℂ) : H k (fibrePoint Y k y z) = 0 := by
  by_cases hk : k = 0
  · subst hk
    exact h0 y hy z
  have hcont : Continuous fun z ↦ H k (fibrePoint Y k y z) :=
    continuous_iff_continuousAt.2 fun z ↦
      (analyticAt_fibrePoint Y k y (hhol k y hy z)).continuousAt
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := 0) (y := k) (Ne.symm hk)
  revert z
  apply eq_zero_of_continuous_of_ne_zero hcont j
  intro z hz
  have hw0 : (Fin.insertNth k (1 : ℂ) z : Fin (n + 1) → ℂ) 0 ≠ 0 := by
    rw [← hj, Fin.insertNth_apply_succAbove]
    exact hz
  have hwk : (Fin.insertNth k (1 : ℂ) z : Fin (n + 1) → ℂ) k = 1 := Fin.insertNth_apply_same _ _ _
  have hP : fibrePoint Y k y z = chartPoint Y 0 y _ hw0 := chartPoint_eq Y k 0 y _ _ hw0
  rw [hP]
  have h0' : H 0 (chartPoint Y 0 y _ hw0) = 0 := by
    rw [chartPoint_eq_fibrePoint]
    exact h0 y hy _
  have ht := htrans k y hy _ hw0 (by rw [hwk]; exact one_ne_zero)
  rw [h0'] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_right
    (pow_ne_zero _ (div_ne_zero (by rw [hwk]; exact one_ne_zero) hw0))

end Growth

end Langlands.Cohomology.ArtinComparison.TwistFrames
