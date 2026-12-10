import Langlands.Analysis.SeveralComplex.RectangleMultiplicativeSplitting

/-! # Splitting products of two unipotents across a rectangle -/

open Complex Set

namespace Langlands.Analysis.SeveralComplex

private theorem one_add_mul_one_sub {A : Type*} [Ring A] {x : A} (hx : x * x = 0) :
    (1 + x) * (1 - x) = 1 := by
  simp [mul_sub, add_mul, hx]

private theorem one_sub_mul_one_add {A : Type*} [Ring A] {x : A} (hx : x * x = 0) :
    (1 - x) * (1 + x) = 1 := by
  simp [sub_mul, mul_add, hx]

/-- A product of two square-zero unipotents on a neighborhood of a compact
rectangular face splits into invertible analytic factors on the two sides. -/
theorem exists_unipotent_split_near_rectangle_face
    {E B C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]
    {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A] [CompleteSpace A]
    (h1 : ‖(1 : A)‖ ≤ 1) (U : B →L[ℂ] A) (V : C →L[ℂ] A)
    (hU : ∀ x, U x * U x = 0) (hV : ∀ x, V x * V x = 0)
    {K : Set E} (hK : IsCompact K) {s c d : ℝ} (hcd : c ≤ d)
    {O : Set (E × ℂ)} (hO : IsOpen O) (hface : K ×ˢ ({s} ×ℂ Icc c d) ⊆ O)
    {f : E × ℂ → B} {g : E × ℂ → C} (hf : AnalyticOnNhd ℂ f O)
    (hg : AnalyticOnNhd ℂ g O) :
    ∃ L R : Set (E × ℂ), IsOpen L ∧ IsOpen R ∧
      K ×ˢ (Iic s ×ℂ Icc c d) ⊆ L ∧ K ×ˢ (Ici s ×ℂ Icc c d) ⊆ R ∧
      L ∩ R ⊆ O ∧ ∃ P Q : E × ℂ → A,
      AnalyticOnNhd ℂ P L ∧ AnalyticOnNhd ℂ Q R ∧
      (∀ p ∈ L, IsUnit (P p)) ∧ (∀ p ∈ R, IsUnit (Q p)) ∧
      ∀ p ∈ L ∩ R, ((1 + U (f p)) * (1 + V (g p))) * Q p = P p := by
  obtain ⟨S, W, hS, hW, hKS, hFW, hSW⟩ :=
    exists_open_product_neighborhood hK (isCompact_singleton.reProdIm isCompact_Icc) hO hface
  obtain ⟨a, b, c', d', has, hsb, hcc, hdd, hBW⟩ := exists_rectangle_neighborhood hW hcd hFW
  have hSO : S ×ˢ (Icc a b ×ℂ Icc c' d') ⊆ O :=
    (prod_mono Subset.rfl hBW).trans hSW
  let m := min (min (s - a) (b - s)) (min (c - c') (d' - d))
  have hm : 0 < m := by
    dsimp [m]
    exact lt_min (lt_min (sub_pos.mpr has) (sub_pos.mpr hsb))
      (lt_min (sub_pos.mpr hcc) (sub_pos.mpr hdd))
  let h := m / 4
  have hh : 0 < h := div_pos hm (by norm_num)
  have hmargin (x : ℝ) (hx : m ≤ x) : 2 * h < x := by dsimp [h]; linarith
  have ha := hmargin _ ((min_le_left _ _).trans (min_le_left (s - a) (b - s)))
  have hb := hmargin _ ((min_le_left _ _).trans (min_le_right (s - a) (b - s)))
  have hc := hmargin _ ((min_le_right _ _).trans (min_le_left (c - c') (d' - d)))
  have hd := hmargin _ ((min_le_right _ _).trans (min_le_right (c - c') (d' - d)))
  let D := Icc (s - 2 * h) (s + 2 * h) ×ℂ Icc (c - 2 * h) (d + 2 * h)
  have hD : IsCompact D := isCompact_Icc.reProdIm isCompact_Icc
  have hDinside : D ⊆ Ioo a b ×ℂ Ioo c' d' := by
    intro z hz
    exact ⟨⟨lt_of_lt_of_le (by linarith only [ha]) hz.1.1,
      lt_of_le_of_lt hz.1.2 (by linarith only [hb])⟩,
      ⟨lt_of_lt_of_le (by linarith only [hc]) hz.2.1,
      lt_of_le_of_lt hz.2.2 (by linarith only [hd])⟩⟩
  have hDO : S ×ˢ D ⊆ O := by
    intro p hp
    have h' := hDinside hp.2
    exact hSO ⟨hp.1, Ioo_subset_Icc_self h'.1, Ioo_subset_Icc_self h'.2⟩
  obtain ⟨δ, hδ, hsplit⟩ :=
    exists_rectangle_mul_split_of_small_bound (E := E) h1 hcd hh
  let F (x : B × C) := (1 + U x.1) * (1 + V x.2)
  let G (x : B × C) := (1 - V x.2) * (1 - U x.1)
  have hFG (x : B × C) : F x * G x = 1 := by
    calc
      _ = (1 + U x.1) * (((1 + V x.2) * (1 - V x.2)) * (1 - U x.1)) := by
        simp only [F, G, mul_assoc]
      _ = 1 := by rw [one_add_mul_one_sub (hV x.2), one_mul, one_add_mul_one_sub (hU x.1)]
  have hGF (x : B × C) : G x * F x = 1 := by
    calc
      _ = (1 - V x.2) * (((1 - U x.1) * (1 + U x.1)) * (1 + V x.2)) := by
        simp only [F, G, mul_assoc]
      _ = 1 := by rw [one_sub_mul_one_add (hU x.1), one_mul, one_sub_mul_one_add (hV x.2)]
  let w (p : E × ℂ) := (f p, g p)
  let J := w '' (K ×ˢ D)
  have hJO := (prod_mono hKS Subset.rfl).trans hDO
  have hJ : IsCompact J := (hK.prod hD).image_of_continuousOn
    ((hf.continuousOn.mono hJO).prodMk (hg.continuousOn.mono hJO))
  let N := {q : (B × C) × (B × C) | ‖G (q.1 + q.2) * F q.1 - 1‖ < δ}
  have hNo : IsOpen N := isOpen_lt (by dsimp [G, F]; fun_prop) continuous_const
  have hJN : J ×ˢ ({0} : Set (B × C)) ⊆ N := by
    intro q hq
    have hq₀ : q.2 = 0 := hq.2
    change ‖G (q.1 + q.2) * F q.1 - 1‖ < δ
    simpa [hq₀, hGF] using hδ
  obtain ⟨J', W', _, hW', hJJ', h0W', hJW⟩ :=
    exists_open_product_neighborhood hJ isCompact_singleton hNo hJN
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW'.mem_nhds (h0W' (mem_singleton 0)))
  obtain ⟨f', hf', hff'⟩ := exists_analytic_approximation_on_rectangle_finiteDimensional
    hS hK hKS (has.le.trans hsb.le) (hcc.le.trans (hcd.trans hdd.le)) hD hDinside
    (hf.mono hSO) hε
  obtain ⟨g', hg', hgg'⟩ := exists_analytic_approximation_on_rectangle_finiteDimensional
    hS hK hKS (has.le.trans hsb.le) (hcc.le.trans (hcd.trans hdd.le)) hD hDinside
    (hg.mono hSO) hε
  let w' (p : E × ℂ) := (f' p, g' p)
  let H (p : E × ℂ) := F (w' p)
  let Hinv (p : E × ℂ) := G (w' p)
  let T (p : E × ℂ) := F (w p)
  let T' (p : E × ℂ) := Hinv p * T p
  have hclose : ∀ p ∈ K ×ˢ D, ‖T' p - 1‖ < δ := by
    intro p hp
    have hdiff : w' p - w p ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
      exact ⟨by simpa only [w, w', Prod.fst_sub, norm_sub_rev] using hff' p hp,
        by simpa only [w, w', Prod.snd_sub, norm_sub_rev] using hgg' p hp⟩
    have hsmall := hJW (show (w p, w' p - w p) ∈ J' ×ˢ W' from
      ⟨hJJ' ⟨p, hp, rfl⟩, hball hdiff⟩)
    change ‖G (w p + (w' p - w p)) * F (w p) - 1‖ < δ at hsmall
    simpa only [add_sub_cancel, T', Hinv, T] using hsmall
  have hHa : AnalyticOnNhd ℂ H (S ×ˢ (univ : Set ℂ)) := fun p hp =>
    (analyticAt_const.add ((U.analyticAt _).comp (hf' p hp))).mul
      (analyticAt_const.add ((V.analyticAt _).comp (hg' p hp)))
  have hTa : AnalyticOnNhd ℂ T' ((S ×ˢ (univ : Set ℂ)) ∩ O) := fun p hp =>
    ((analyticAt_const.sub ((V.analyticAt _).comp (hg' p hp.1))).mul
      (analyticAt_const.sub ((U.analyticAt _).comp (hf' p hp.1)))).mul
    ((analyticAt_const.add ((U.analyticAt _).comp (hf p hp.2))).mul
      (analyticAt_const.add ((V.analyticAt _).comp (hg p hp.2))))
  let M := ((S ×ˢ (univ : Set ℂ)) ∩ O) ∩ {p | ‖T' p - 1‖ < δ}
  have hM : IsOpen M :=
    (hTa.continuousOn.sub continuousOn_const).norm.isOpen_inter_preimage
      ((hS.prod isOpen_univ).inter hO) isOpen_Iio
  have hKM : K ×ˢ D ⊆ M := fun p hp => ⟨⟨⟨hKS hp.1, mem_univ _⟩, hJO hp⟩, hclose p hp⟩
  obtain ⟨S₁, W₁, hS₁, _, hKS₁, hDW₁, hS₁W₁⟩ := exists_open_product_neighborhood hK hD hM hKM
  let S' := S ∩ S₁
  have hS'D : S' ×ˢ D ⊆ M := (prod_mono inter_subset_right hDW₁).trans hS₁W₁
  obtain ⟨P₀, Q, hP₀, hQ, hPu, hQu, hPQ⟩ := hsplit (hS.inter hS₁)
    (hTa.mono (hS'D.trans inter_subset_left))
    (fun p hp => (show ‖T' p - 1‖ < δ from (hS'D hp).2).le)
  let L := S' ×ˢ (Iio (s + h) ×ℂ Ioo (c - h) (d + h))
  let R := S' ×ˢ (Ioi (s - h) ×ℂ Ioo (c - h) (d + h))
  have hleft : K ×ˢ (Iic s ×ℂ Icc c d) ⊆ L := by
    intro p hp
    exact ⟨⟨hKS hp.1, hKS₁ hp.1⟩, hp.2.1.trans_lt (lt_add_of_pos_right _ hh),
      (sub_lt_self _ hh).trans_le hp.2.2.1, hp.2.2.2.trans_lt (lt_add_of_pos_right _ hh)⟩
  have hright : K ×ˢ (Ici s ×ℂ Icc c d) ⊆ R := by
    intro p hp
    exact ⟨⟨hKS hp.1, hKS₁ hp.1⟩, (sub_lt_self _ hh).trans_le hp.2.1,
      (sub_lt_self _ hh).trans_le hp.2.2.1, hp.2.2.2.trans_lt (lt_add_of_pos_right _ hh)⟩
  have hLR : L ∩ R ⊆ S' ×ˢ (Ioo (s - h) (s + h) ×ℂ Ioo (c - h) (d + h)) :=
    fun _ hp => ⟨hp.1.1, ⟨hp.2.2.1, hp.1.2.1⟩, hp.1.2.2⟩
  have hLRO : L ∩ R ⊆ O := by
    intro p hp
    have h' := hLR hp
    exact (hS'D ⟨h'.1, ⟨by linarith only [hh, h'.2.1.1], by linarith only [hh, h'.2.1.2]⟩,
      ⟨by linarith only [hh, h'.2.2.1], by linarith only [hh, h'.2.2.2]⟩⟩).1.2
  refine ⟨L, R, (hS.inter hS₁).prod (isOpen_Iio.reProdIm isOpen_Ioo),
    (hS.inter hS₁).prod (isOpen_Ioi.reProdIm isOpen_Ioo), hleft, hright, hLRO,
    fun p => H p * P₀ p, Q, fun p hp => (hHa p ⟨hp.1.1, mem_univ _⟩).mul (hP₀ p hp),
    hQ, fun p hp => (isUnit_iff_exists.mpr ⟨_, hFG (w' p), hGF (w' p)⟩).mul (hPu p hp),
    hQu, fun p hp => ?_⟩
  have heq := hPQ p (hLR hp)
  change Hinv p * T p * Q p = P₀ p at heq
  change T p * Q p = H p * P₀ p
  rw [← heq, ← mul_assoc, ← mul_assoc, show H p * Hinv p = 1 from hFG (w' p), one_mul]

end Langlands.Analysis.SeveralComplex
