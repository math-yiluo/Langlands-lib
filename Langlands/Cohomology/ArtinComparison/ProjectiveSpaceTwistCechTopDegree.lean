import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistCechRetraction

/-! # Local Čech exactness of `𝒪(D)ᵃⁿ` on `ℙⁿ_Y` for the standard charts

Let `Y` be affine and locally of finite type over `ℂ` and `D ≥ 0`. Removing the indices
`0, …, n` one after the other by the regular part homotopies leaves, from a Čech cocycle of
positive degree `q + 1`, a cohomologous cocycle that vanishes on every tuple missing an index. Below the top degree this is zero. In the top degree `q + 1 = n` its only component is,
in the frame `X n ^ D` over a point of `Y`, a function of the ratios `u_l = X l / X n`
from which the regular parts in `u_0, …, u_{n-1}` have been removed. Such a function is bounded
where all `|u_l| ≥ 2`. In the frame `X 0 ^ D` and the ratio `ζ = X n / X 0` it is then bounded
near `ζ = 0`, as `D ≥ 0`, so it equals its regular part in `ζ`, and the last step removes it. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Filter Topology
open TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology Langlands.ComplexAnalysis.RegularPart

namespace Langlands.ComplexAnalysis.RegularPart

/-- Let `F : ℕ → (Fin N → ℂ) → ℂ` be such that `F 0` is continuous at every point of the torus
`|u_l| = 1`, and, for every `m < N` and every `u` with all coordinates nonzero, the slice
`ζ ↦ F m (update u m ζ)` is holomorphic on `ℂ \ {0}` and
`F (m + 1) u = F m u - regPart (ζ ↦ F m (update u m ζ)) (u m)`. Then `F N` is bounded on the
region where all `|u_l| ≥ 2`. -/
theorem exists_bound_iterate_sub_regPart {N : ℕ} (F : ℕ → (Fin N → ℂ) → ℂ)
    (h0 : ∀ u : Fin N → ℂ, (∀ l, ‖u l‖ = 1) → ContinuousAt (F 0) u)
    (hdiff : ∀ (m : ℕ) (hm : m < N) (u : Fin N → ℂ), (∀ l, u l ≠ 0) →
      DifferentiableOn ℂ (fun ζ => F m (Function.update u ⟨m, hm⟩ ζ)) {0}ᶜ)
    (hstep : ∀ (m : ℕ) (hm : m < N) (u : Fin N → ℂ), (∀ l, u l ≠ 0) →
      F (m + 1) u = F m u - regPart (fun ζ => F m (Function.update u ⟨m, hm⟩ ζ)) (u ⟨m, hm⟩)) :
    ∃ C, 0 ≤ C ∧ ∀ u : Fin N → ℂ, (∀ l, 2 ≤ ‖u l‖) → ‖F N u‖ ≤ C := by
  have key : ∀ m ≤ N, ∃ C, 0 ≤ C ∧ ∀ u : Fin N → ℂ, (∀ l : Fin N, (l : ℕ) < m → 2 ≤ ‖u l‖) →
      (∀ l : Fin N, m ≤ (l : ℕ) → ‖u l‖ = 1) → ‖F m u‖ ≤ C := by
    intro m hm
    induction m with
    | zero =>
      have hK : IsCompact (Set.pi Set.univ fun _ : Fin N => Metric.sphere (0 : ℂ) 1) :=
        isCompact_univ_pi fun _ => isCompact_sphere 0 1
      have hcont : ContinuousOn (F 0) (Set.pi Set.univ fun _ : Fin N => Metric.sphere (0 : ℂ) 1) :=
        fun u hu => (h0 u fun l => by simpa using hu l (Set.mem_univ l)).continuousWithinAt
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
      refine ⟨max C 0, le_max_right _ _, fun u _ hu => (hC u fun l _ => ?_).trans (le_max_left _ _)⟩
      simpa using hu l (Nat.zero_le _)
    | succ m ih =>
      obtain ⟨C, hC0, hC⟩ := ih (Nat.le_of_succ_le hm)
      refine ⟨C, hC0, fun u hu1 hu2 => ?_⟩
      have hmN : m < N := hm
      have hne : ∀ l, u l ≠ 0 := by
        intro l h
        rcases lt_or_ge (l : ℕ) (m + 1) with hl | hl
        · have := hu1 l hl
          rw [h, norm_zero] at this
          norm_num at this
        · have := hu2 l hl
          rw [h, norm_zero] at this
          norm_num at this
      have hum : 2 ≤ ‖u ⟨m, hmN⟩‖ := hu1 ⟨m, hmN⟩ (Nat.lt_succ_self m)
      have hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
          ‖F m (Function.update u ⟨m, hmN⟩ ζ)‖ ≤ C := by
        intro ζ hζ
        have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
        refine hC _ (fun l hl => ?_) (fun l hl => ?_)
        · have hlm : l ≠ ⟨m, hmN⟩ := fun h => by
            rw [h] at hl
            exact lt_irrefl _ hl
          rw [Function.update_of_ne hlm]
          exact hu1 l (Nat.lt_succ_of_lt hl)
        · by_cases hlm : l = ⟨m, hmN⟩
          · rw [hlm, Function.update_self]
            exact hζ1
          · rw [Function.update_of_ne hlm]
            refine hu2 l ?_
            have : (l : ℕ) ≠ m := fun h => hlm (Fin.ext h)
            omega
      have hb := norm_sub_regPart_le (hdiff m hmN u hne) (x := u ⟨m, hmN⟩) one_pos
        (by linarith) hsph
      beta_reduce at hb
      rw [Function.update_eq_self] at hb
      rw [hstep m hmN u hne]
      refine hb.trans ?_
      rw [one_mul]
      exact div_le_self hC0 (by linarith)
  obtain ⟨C, hC0, hC⟩ := key N le_rfl
  exact ⟨C, hC0, fun u hu => hC u (fun l _ => hu l) (fun l hl => absurd l.isLt (not_lt.2 hl))⟩

end Langlands.ComplexAnalysis.RegularPart

namespace Langlands.Cohomology.ArtinComparison.TwistFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n D : ℕ} {Y : Over (Spec (.of ℂ))}

theorem fibrePoint_mem_chartOpenAn (i l : Fin (n + 1)) (y : complexPoints Y) (u : Fin n → ℂ)
    (h : Fin.insertNth (α := fun _ => ℂ) i 1 u l ≠ 0) :
    fibrePoint Y i y u ∈ chartOpenAn n Y l := by
  rw [fibrePoint, chartPoint_eq Y i l y _ _ h]
  exact chartPoint_mem Y l y _ h

theorem ratioSubst_fibrePoint (i : Fin (n + 1)) (j : Fin n) (y : complexPoints Y)
    (u : Fin n → ℂ) (ζ : ℂ) :
    ratioSubst Y i j (fibrePoint Y i y u) ζ = fibrePoint Y i y (Function.update u j ζ) := by
  rw [ratioSubst, chartRatio_fibrePoint, proj_fibrePoint]

/-- The ratio `X (i.succAbove j) / X i` does not vanish on the intersection of the charts of `X i`
and `X (i.succAbove j)`. -/
theorem chartRatio_ne_zero {i : Fin (n + 1)} {j : Fin n}
    {x : complexPoints (complexProjectiveSpace n Y)} (hxi : x ∈ chartOpenAn n Y i)
    (hxk : x ∈ chartOpenAn n Y (i.succAbove j)) : chartRatio Y i x j ≠ 0 := by
  rw [eq_fibrePoint_chartRatio i hxi, fibrePoint] at hxk
  simpa using ne_zero_of_chartPoint_mem i (i.succAbove j) _ hxk

/-- Substituting a nonzero value for a ratio `X k / X i` with `i ∈ τ` keeps the points of `U_τ`
in `U_τ`. -/
theorem ratioSubst_mem_cechOpen_of_ne_zero {V : Opens (complexPoints Y)} {q : ℕ}
    {τ : Fin (q + 1) ↪o Fin (n + 1)} {i : Fin (n + 1)} (hi : i ∈ Set.range τ) (j : Fin n)
    {x : complexPoints (complexProjectiveSpace n Y)}
    (hx : x ∈ cechOpen (chartOpenAn n Y) (preimageAn n Y V) τ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ratioSubst Y i j x ζ ∈ cechOpen (chartOpenAn n Y) (preimageAn n Y V) τ := by
  have hxi := cechOpen_le_chartOpenAn V τ hi hx
  rw [mem_cechOpen_chartOpenAn] at hx ⊢
  refine ⟨fun l hl => ?_, by rw [proj_ratioSubst]; exact hx.2⟩
  by_cases hl' : l = i.succAbove j
  · subst hl'
    exact ratioSubst_mem_chartOpenAn_succAbove i j x hζ
  · exact ratioSubst_mem_chartOpenAn_of_ne i j hxi hl' (hx.1 l hl) ζ

variable [IsAffine Y.left] [LocallyOfFiniteType Y.hom]

/-- Along the fibre over a point `y` of `Y`, the coordinate of a section in the frame `X i ^ D`
is a continuous function of the ratios `u` of the chart of `X i`, at every `u₀` whose fibre point
lies in the domain of the section. -/
theorem continuousAt_coordFun_fibrePoint (i : Fin (n + 1))
    {W : Opens (complexPoints (complexProjectiveSpace n Y))} (s : (twistAn n D Y).val.obj (op W))
    (y : complexPoints Y) {u₀ : Fin n → ℂ} (hu₀ : fibrePoint Y i y u₀ ∈ W) :
    ContinuousAt (fun u => coordFun i s (fibrePoint Y i y u)) u₀ := by
  obtain ⟨M, b, hb⟩ := exists_generators Y
  obtain ⟨G, ε, hε, hG, hfG⟩ := exists_analyticOnNhd_ball_coords (c := chartCoords Y b i)
    (isAffineOpen_projectiveSpaceStandardOpen n Y.left i) (chartCoords_poly Y b hb i)
    (chartPoint_mem Y i y _ _) (isComplexAnalyticAt_coordFun i s hu₀ (chartPoint_mem Y i y _ _))
  obtain ⟨a, ha⟩ : ∃ a : Fin M → ℂ, a = fun k => complexLocalValue Y ⊤ (b k) y := ⟨_, rfl⟩
  have hcont : Continuous (fun u : Fin n → ℂ => (Sum.elim a u : Fin M ⊕ Fin n → ℂ)) := by
    refine continuous_pi fun t => ?_
    rcases t with k | j
    · exact continuous_const
    · exact continuous_apply j
  have hdist : ∀ u : Fin n → ℂ,
      dist (Sum.elim a u : Fin M ⊕ Fin n → ℂ) (Sum.elim a u₀) ≤ dist u u₀ := fun u =>
    (dist_pi_le_iff dist_nonneg).2 fun t => by
      rcases t with k | j
      · simp
      · exact dist_le_pi_dist u u₀ j
  have hGc : ContinuousAt G (Sum.elim a u₀) := by
    have := (hG _ (Metric.mem_ball_self hε)).continuousAt
    rwa [chartCoords_fibrePoint, ← ha] at this
  refine (hGc.comp hcont.continuousAt).congr ?_
  filter_upwards [Metric.ball_mem_nhds u₀ hε] with u hu
  have h1 := hfG (fibrePoint Y i y u) (chartPoint_mem Y i y _ _) (by
    rw [chartCoords_fibrePoint, chartCoords_fibrePoint, ← ha]
    exact (hdist u).trans_lt hu)
  rw [h1, chartCoords_fibrePoint, ← ha]
  rfl

/-- **The top degree.** Let `Y` be affine and locally of finite type over `ℂ`, `D ≥ 0` and
`V ⊆ Y(ℂ)` open. For `n = q + 1`, removing all indices `0, …, n` by the regular part steps from
any Čech cochain of degree `q + 1` of `𝒪(D)ᵃⁿ` over the preimage of `V` leaves zero. -/
theorem cechRetractionIter_twistCechRetraction_top (V : Opens (complexPoints Y)) {q : ℕ}
    (c : CechCochain (twistAn (q + 1) D Y).val.presheaf (chartOpenAn (q + 1) Y)
      (preimageAn (q + 1) Y V) (q + 1)) :
    cechRetractionIter (twistCechRetraction (q + 1) D Y V) q (q + 2) c = 0 := by
  funext σ
  have hsurj : Function.Surjective σ := Finite.injective_iff_surjective.1 σ.injective
  have hWl : ∀ l, cechOpen (chartOpenAn (q + 1) Y) (preimageAn (q + 1) Y V) σ ≤
      chartOpenAn (q + 1) Y l := fun l => cechOpen_le_chartOpenAn V σ (hsurj l)
  have hstep : ∀ (m : ℕ) (hm : m < q + 2) (i : Fin (q + 2)) (j : Fin (q + 1)),
      i.succAbove j = ⟨m, hm⟩ →
      ∀ x ∈ cechOpen (chartOpenAn (q + 1) Y) (preimageAn (q + 1) Y V) σ,
      coordFun i (cechRetractionIter (twistCechRetraction (q + 1) D Y V) q (m + 1) c σ) x =
        coordFun i (cechRetractionIter (twistCechRetraction (q + 1) D Y V) q m c σ) x -
          regPart (fun ζ => coordFun i
            (cechRetractionIter (twistCechRetraction (q + 1) D Y V) q m c σ)
            (ratioSubst Y i j x ζ)) (chartRatio Y i x j) := by
    intro m hm i j hj x hx
    obtain ⟨p, hp⟩ := hsurj ⟨m, hm⟩
    have hi : i ∈ Set.range (cechFace σ p) := by
      rw [range_cechFace, hp]
      exact ⟨hsurj i, fun h => Fin.succAbove_ne i j (hj.trans (Set.mem_singleton_iff.1 h).symm)⟩
    have hxf := cechOpen_le_face _ _ σ p hx
    rw [cechRetractionIter_succ_of_lt _ hm, cechRetractionStep_apply_of_eq _ _ σ p hp,
      coordFun_sub, presheafRes_twistAn, coordFun_res i _ _ hx,
      coordFun_twistCechRetraction_retr V _ _ _ _ hi hj hxf]
    congr 1
    exact congrFun (regPart_congr fun ζ hζ => coordFun_res i _ _
      (ratioSubst_mem_cechOpen_cechInsert hj _ (cechOpen_le_chartOpenAn V _ hi) hxf hζ)) _
  refine ext_of_coordFun 0 (hWl 0) fun x hx => ?_
  refine Eq.trans ?_ (coordFun_zero 0 _ x).symm
  have hx0 : x ∈ chartOpenAn (q + 1) Y 0 := hWl 0 hx
  obtain ⟨y, v, hv0, rfl⟩ : ∃ y v hv0, x = chartPoint Y 0 y v hv0 :=
    ⟨_, _, _, eq_fibrePoint_chartRatio 0 hx0⟩
  have hyV : y ∈ V := by
    have := (mem_cechOpen_chartOpenAn.1 hx).2
    rwa [proj_chartPoint] at this
  have hv : ∀ k, v k ≠ 0 := fun k => ne_zero_of_chartPoint_mem 0 k hv0 (hWl k hx)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → (Fin (q + 1) → ℂ) → ℂ, ∀ m u, F m u =
      coordFun (Fin.last (q + 1))
        (cechRetractionIter (twistCechRetraction (q + 1) D Y V) q m c σ)
        (fibrePoint Y (Fin.last (q + 1)) y u) := ⟨_, fun _ _ => rfl⟩
  have hmem : ∀ u : Fin (q + 1) → ℂ, (∀ l, u l ≠ 0) →
      fibrePoint Y (Fin.last (q + 1)) y u ∈
        cechOpen (chartOpenAn (q + 1) Y) (preimageAn (q + 1) Y V) σ := by
    intro u hu
    rw [mem_cechOpen_chartOpenAn]
    refine ⟨fun l _ => fibrePoint_mem_chartOpenAn _ l y u ?_, by rw [proj_fibrePoint]; exact hyV⟩
    rcases Fin.eq_self_or_eq_succAbove (Fin.last (q + 1)) l with rfl | ⟨l', rfl⟩
    · simp
    · rw [Fin.insertNth_apply_succAbove]
      exact hu l'
  have h0 : ∀ u : Fin (q + 1) → ℂ, (∀ l, ‖u l‖ = 1) → ContinuousAt (F 0) u := by
    intro u hu
    have hu' : ∀ l, u l ≠ 0 := fun l h => by simpa [h] using hu l
    rw [show F 0 = _ from funext (hF 0)]
    exact continuousAt_coordFun_fibrePoint _ _ y (hmem u hu')
  have hdiff : ∀ (m : ℕ) (hm : m < q + 1) (u : Fin (q + 1) → ℂ), (∀ l, u l ≠ 0) →
      DifferentiableOn ℂ (fun ζ => F m (Function.update u ⟨m, hm⟩ ζ)) {0}ᶜ := by
    intro m hm u hu
    have hd := differentiableOn_coordFun_ratioSubst (Fin.last (q + 1)) ⟨m, hm⟩
      (cechRetractionIter (twistCechRetraction (q + 1) D Y V) q m c σ)
      (chartPoint_mem Y _ y _ _)
      (fun ζ hζ => ratioSubst_mem_cechOpen_of_ne_zero (hsurj _) _ (hmem u hu) hζ)
    simp only [ratioSubst_fibrePoint, ← hF] at hd
    exact hd
  have hstep' : ∀ (m : ℕ) (hm : m < q + 1) (u : Fin (q + 1) → ℂ), (∀ l, u l ≠ 0) →
      F (m + 1) u = F m u - regPart (fun ζ => F m (Function.update u ⟨m, hm⟩ ζ)) (u ⟨m, hm⟩) := by
    intro m hm u hu
    rw [hF (m + 1) u, hF m u, hstep m (by omega) (Fin.last (q + 1)) ⟨m, hm⟩
      (Fin.ext (by simp)) _ (hmem u hu)]
    simp only [ratioSubst_fibrePoint, chartRatio_fibrePoint, ← hF]
  obtain ⟨C, hC0, hC⟩ := exists_bound_iterate_sub_regPart F h0 hdiff hstep'
  have hk0 : (0 : Fin (q + 2)).succAbove (Fin.last q) = Fin.last (q + 1) := rfl
  rw [hstep (q + 1) (by omega) 0 (Fin.last q) rfl _ hx]
  have hd := differentiableOn_coordFun_ratioSubst 0 (Fin.last q)
    (cechRetractionIter (twistCechRetraction (q + 1) D Y V) q (q + 1) c σ) hx0
    (fun ζ hζ => ratioSubst_mem_cechOpen_of_ne_zero (hsurj 0) _ hx hζ)
  have hr0 : chartRatio Y 0 (chartPoint Y 0 y v hv0) (Fin.last q) ≠ 0 :=
    chartRatio_ne_zero hx0 (hWl _ hx)
  obtain ⟨ε, hε, hbound⟩ : ∃ ε > 0, ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < ε →
      ‖coordFun 0 (cechRetractionIter (twistCechRetraction (q + 1) D Y V) q (q + 1) c σ)
        (ratioSubst Y 0 (Fin.last q) (chartPoint Y 0 y v hv0) ζ)‖ ≤ C := by
    obtain ⟨k₀, hk₀⟩ := Finite.exists_min (fun k => ‖v k‖)
    have hδ : 0 < ‖v k₀‖ := norm_pos_iff.2 (hv k₀)
    have hv0' : 0 < ‖v 0‖ := norm_pos_iff.2 hv0
    refine ⟨min 1 (‖v k₀‖ / (2 * ‖v 0‖)), lt_min one_pos (by positivity), fun ζ hζ hζε => ?_⟩
    have hζ1 : ‖ζ‖ < 1 := hζε.trans_le (min_le_left _ _)
    have hζδ : ‖ζ‖ * (2 * ‖v 0‖) < ‖v k₀‖ :=
      (lt_div_iff₀ (by positivity)).1 (hζε.trans_le (min_le_right _ _))
    have hmemζ := ratioSubst_mem_cechOpen_of_ne_zero (hsurj 0) (Fin.last q) hx hζ
    rw [ratioSubst_chartPoint 0 0 (Fin.last q) y v hv0 hv0 ζ] at hmemζ ⊢
    have hwl : Function.update v ((0 : Fin (q + 2)).succAbove (Fin.last q)) (ζ * v 0)
        (Fin.last (q + 1)) = ζ * v 0 := Function.update_self _ _ _
    have hw0 : Function.update v ((0 : Fin (q + 2)).succAbove (Fin.last q)) (ζ * v 0) 0 = v 0 :=
      Function.update_of_ne (Fin.succAbove_ne 0 (Fin.last q)).symm _ _
    have hvk : Function.update v ((0 : Fin (q + 2)).succAbove (Fin.last q)) (ζ * v 0)
        (Fin.last (q + 1)) ≠ 0 := by
      rw [hwl]
      exact mul_ne_zero hζ hv0
    rw [coordFun_chartPoint_transition' 0 (Fin.last (q + 1)) _ _ hvk hmemζ,
      chartPoint_eq Y 0 (Fin.last (q + 1)) y _ _ hvk, chartPoint_eq_fibrePoint, ← hF, norm_mul,
      norm_pow, hwl, hw0, mul_div_cancel_right₀ _ hv0]
    have hu2 : ∀ m : Fin (q + 1), 2 ≤
        ‖Function.update v ((0 : Fin (q + 2)).succAbove (Fin.last q)) (ζ * v 0)
          ((Fin.last (q + 1)).succAbove m) / (ζ * v 0)‖ := by
      intro m
      rw [Function.update_of_ne (by rw [Fin.succAbove_last]; exact (Fin.castSucc_lt_last m).ne),
        norm_div, norm_mul, le_div_iff₀ (by positivity)]
      have := hk₀ ((Fin.last (q + 1)).succAbove m)
      nlinarith
    calc _ ≤ C * 1 := by
          refine mul_le_mul (hC _ fun m => ?_) (pow_le_one₀ (norm_nonneg _) hζ1.le)
            (by positivity) hC0
          exact hu2 m
      _ = C := mul_one C
  rw [regPart_eq_self_of_bounded hd hε hbound hr0]
  rw [ratioSubst_self 0 _ hx0, sub_self]

/-- **Local Čech exactness of `𝒪(D)ᵃⁿ`.** Let `Y` be affine and locally of finite type over `ℂ`
and `D ≥ 0`. For the cover of `ℙⁿ_Y(ℂ)` by the complex points of the standard charts, every Čech
cocycle of positive degree `q + 1` of `𝒪(D)ᵃⁿ` over the preimage of an open `V ⊆ Y(ℂ)` is a
coboundary over the same preimage (so `V' = V` in `IsLocallyCechExact`). -/
theorem isLocallyCechExact_twistAn (n D q : ℕ) :
    IsLocallyCechExact (twistAn n D Y).val.presheaf
      (complexPointMap (complexProjectiveSpaceProjection n Y)) (chartOpenAn n Y) q := by
  intro b V hb c hc
  refine ⟨V, le_rfl, hb, ?_⟩
  have hres : cechRes (twistAn n D Y).val.presheaf (chartOpenAn n Y)
      (preimage_mono (complexPointMap (complexProjectiveSpaceProjection n Y)) (le_refl V))
      (q + 1) c = c := by
    funext σ
    rw [cechRes_apply]
    exact presheafRes_refl (twistAn n D Y).val.presheaf (c σ)
  rw [hres]
  rcases lt_trichotomy (q + 2) (n + 1) with hlt | heq | hgt
  · exact exists_cechDiff_eq_of_lt (twistCechRetraction n D Y V) hlt c hc
  · obtain rfl : n = q + 1 := by omega
    obtain ⟨e, he⟩ :=
      exists_cechDiff_eq_sub_cechRetractionIter (twistCechRetraction (q + 1) D Y V) c (q + 2)
    exact ⟨e, by rw [he, cechRetractionIter_twistCechRetraction_top V c, sub_zero]⟩
  · have : IsEmpty (Fin (q + 2) ↪o Fin (n + 1)) := isEmpty_orderEmbedding_fin (by omega)
    exact ⟨0, funext fun σ => isEmptyElim σ⟩

end Langlands.Cohomology.ArtinComparison.TwistFrames
