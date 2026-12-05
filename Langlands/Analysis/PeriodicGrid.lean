import Langlands.Analysis.PeriodicFourier
import Langlands.Combinatorics.GridCocycle

/-! # Grids of boxes and periodic bump functions adapted to a lattice

Let `b` be a basis of a finite-dimensional real normed space `E`, indexed by a finite type `J`,
and `Λ` the lattice it spans. For a positive integer `M`, the boxes
`gridBox b M k = {z : |M zⱼ - kⱼ| < 3/4 for all j}` (`zⱼ` the coordinates of `z` in the basis
`b`, `k ∈ ℤ^J`) are open, convex and cover `E`; two of them meet only if their indices are
adjacent in the sense of `Langlands.Combinatorics.GridCocycle.Adj`, and three pairwise adjacent
boxes have a common point. For a `Λ`-periodic open cover of `E`, all boxes are contained in
members of the cover once `M` is large (a Lebesgue number argument on a fundamental
parallelepiped). Finally, the functions `gridBump b M q` are smooth, nonnegative,
`Λ`-periodic bumps around the translates of the box `gridBox b M q` by `Λ`. -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology Metric Module
open Langlands.Analysis.PeriodicFourier
open Langlands.Combinatorics.GridCocycle (Adj adj_symm)
open scoped ContDiff

namespace Langlands.Analysis.PeriodicGrid

variable {J : Type*} [Fintype J] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Boxes

theorem repr_latticePoint (b : Basis J ℝ E) (m : J → ℤ) (j : J) :
    b.repr (latticePoint b m) j = m j := by
  rw [latticePoint, Basis.repr_sum_self]

theorem continuous_repr_apply (b : Basis J ℝ E) (j : J) : Continuous fun z => b.repr z j := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  exact (b.coord j).continuous_of_finiteDimensional

/-- The open box of the grid of mesh `1 / M` with index `k`. -/
def gridBox (b : Basis J ℝ E) (M : ℕ) (k : J → ℤ) : Set E :=
  {z | ∀ j, |(M : ℝ) * b.repr z j - k j| < 3 / 4}

/-- The point with grid coordinates `x`, that is with coordinates `x j / M` in the basis `b`. -/
def gridPoint (b : Basis J ℝ E) (M : ℕ) (x : J → ℝ) : E :=
  ∑ j, (x j / M) • b j

theorem repr_gridPoint (b : Basis J ℝ E) (M : ℕ) (x : J → ℝ) (j : J) :
    b.repr (gridPoint b M x) j = x j / M := by
  rw [gridPoint, Basis.repr_sum_self]

theorem isOpen_gridBox (b : Basis J ℝ E) (M : ℕ) (k : J → ℤ) : IsOpen (gridBox b M k) := by
  have : gridBox b M k = ⋂ j, {z | |(M : ℝ) * b.repr z j - k j| < 3 / 4} := by
    ext z
    simp [gridBox]
  rw [this]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (((continuous_const.mul (continuous_repr_apply b j)).sub continuous_const).abs)
      continuous_const

omit [Fintype J] in
theorem convex_gridBox (b : Basis J ℝ E) (M : ℕ) (k : J → ℤ) : Convex ℝ (gridBox b M k) := by
  have : gridBox b M k =
      ⋂ j, ((M : ℝ) • b.coord j) ⁻¹' Ioo ((k j : ℝ) - 3 / 4) (k j + 3 / 4) := by
    ext z
    simp only [gridBox, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioo, LinearMap.smul_apply,
      Basis.coord_apply, smul_eq_mul]
    refine forall_congr' fun j => ?_
    rw [abs_sub_lt_iff]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  rw [this]
  exact convex_iInter fun j => (convex_Ioo _ _).linear_preimage _

omit [Fintype J] in
theorem mem_gridBox_round (b : Basis J ℝ E) (M : ℕ) (z : E) :
    z ∈ gridBox b M (fun j => round ((M : ℝ) * b.repr z j)) := by
  intro j
  have := abs_sub_round ((M : ℝ) * b.repr z j)
  linarith

omit [Fintype J] in
theorem adj_of_mem_gridBox {b : Basis J ℝ E} {M : ℕ} {k k' : J → ℤ} {z : E}
    (hk : z ∈ gridBox b M k) (hk' : z ∈ gridBox b M k') : Adj k k' := by
  intro j
  have h1 := hk j
  have h2 := hk' j
  have h : ((|k j - k' j| : ℤ) : ℝ) < 2 := by
    rw [Int.cast_abs, Int.cast_sub]
    have e : (k j : ℝ) - k' j =
        ((M : ℝ) * b.repr z j - k' j) - ((M : ℝ) * b.repr z j - k j) := by ring
    rw [e]
    calc _ ≤ |(M : ℝ) * b.repr z j - k' j| + |(M : ℝ) * b.repr z j - k j| := abs_sub _ _
      _ < 2 := by linarith
  have h2 : |k j - k' j| < 2 := by exact_mod_cast h
  linarith [Int.lt_iff_add_one_le.mp h2]

theorem gridPoint_mem_gridBox (b : Basis J ℝ E) {M : ℕ} (hM : M ≠ 0) {k : J → ℤ}
    {x : J → ℝ} (h : ∀ j, |x j - k j| < 3 / 4) : gridPoint b M x ∈ gridBox b M k := by
  intro j
  rw [repr_gridPoint, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hM)]
  exact h j

theorem abs_centroid_sub_lt {a a' a'' : ℤ} (h' : |a - a'| ≤ 1) (h'' : |a - a''| ≤ 1) :
    |((a : ℝ) + a' + a'') / 3 - a| < 3 / 4 := by
  rw [abs_le] at h' h''
  have e1 : (-1 : ℝ) ≤ a - a' := by exact_mod_cast h'.1
  have e2 : (a : ℝ) - a' ≤ 1 := by exact_mod_cast h'.2
  have e3 : (-1 : ℝ) ≤ a - a'' := by exact_mod_cast h''.1
  have e4 : (a : ℝ) - a'' ≤ 1 := by exact_mod_cast h''.2
  rw [abs_lt]
  constructor <;> linarith

/-- Three pairwise adjacent boxes have a common point, namely the point whose grid coordinates
are the averages of the three indices. -/
theorem centroid_mem_gridBox (b : Basis J ℝ E) {M : ℕ} (hM : M ≠ 0) {k k' k'' : J → ℤ}
    (h' : Adj k k') (h'' : Adj k k'') :
    gridPoint b M (fun j => ((k j : ℝ) + k' j + k'' j) / 3) ∈ gridBox b M k :=
  gridPoint_mem_gridBox b hM fun j => abs_centroid_sub_lt (h' j) (h'' j)

/-- The point with grid coordinates `(k + k' + k'') / 3` lies in each of three pairwise adjacent
boxes. -/
theorem centroid_mem_gridBox_inter (b : Basis J ℝ E) {M : ℕ} (hM : M ≠ 0) {k k' k'' : J → ℤ}
    (h₁ : Adj k k') (h₂ : Adj k' k'') (h₃ : Adj k k'') :
    gridPoint b M (fun j => ((k j : ℝ) + k' j + k'' j) / 3) ∈
      gridBox b M k ∩ gridBox b M k' ∩ gridBox b M k'' := by
  refine ⟨⟨centroid_mem_gridBox b hM h₁ h₃, gridPoint_mem_gridBox b hM fun j => ?_⟩,
    gridPoint_mem_gridBox b hM fun j => ?_⟩
  · have := abs_centroid_sub_lt (adj_symm h₁ j) (h₂ j)
    rwa [show ((k' j : ℝ) + k j + k'' j) = k j + k' j + k'' j by ring] at this
  · have := abs_centroid_sub_lt (adj_symm h₃ j) (adj_symm h₂ j)
    rwa [show ((k'' j : ℝ) + k j + k' j) = k j + k' j + k'' j by ring] at this

theorem gridBox_add_latticePoint (b : Basis J ℝ E) (M : ℕ) (k m : J → ℤ) (z : E) :
    z + latticePoint b m ∈ gridBox b M (k + (M : ℤ) • m) ↔ z ∈ gridBox b M k := by
  simp only [gridBox, mem_ofPred_eq, map_add, Finsupp.add_apply, repr_latticePoint, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  refine forall_congr' fun j => ?_
  rw [show (M : ℝ) * (b.repr z j + m j) - (k j + M * m j) = M * b.repr z j - k j by ring]

theorem gridBox_subset_ball (b : Basis J ℝ E) {M : ℕ} (hM : M ≠ 0) (k : J → ℤ) :
    gridBox b M k ⊆ ball (gridPoint b M fun j => (k j : ℝ)) ((∑ j, ‖b j‖ + 1) / M) := by
  intro z hz
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  rw [mem_ball, dist_eq_norm]
  have e : z - gridPoint b M (fun j => (k j : ℝ)) = ∑ j, (b.repr z j - k j / M) • b j := by
    conv_lhs => rw [← b.sum_repr z]
    simp only [gridPoint, sub_smul, Finset.sum_sub_distrib]
  rw [e]
  have hj : ∀ j, |b.repr z j - k j / M| ≤ 3 / 4 / M := by
    intro j
    rw [le_div_iff₀ hMpos, ← abs_of_pos hMpos, ← abs_mul, abs_of_pos hMpos]
    have := hz j
    rw [show (b.repr z j - k j / M) * M = M * b.repr z j - k j by field_simp]
    exact this.le
  calc ‖∑ j, (b.repr z j - k j / M) • b j‖ ≤ ∑ j, ‖(b.repr z j - k j / M) • b j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j, 3 / 4 / M * ‖b j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hj j) (norm_nonneg _)
    _ = 3 / 4 / M * ∑ j, ‖b j‖ := by rw [Finset.mul_sum]
    _ < (∑ j, ‖b j‖ + 1) / M := by
        have hS : 0 ≤ ∑ j, ‖b j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
        rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hMpos]
        linarith

/-- **Lebesgue number of a periodic open cover.** -/
theorem exists_ball_subset_of_periodic {ι : Type*} (b : Basis J ℝ E) {W : ι → Set E}
    (hWo : ∀ i, IsOpen (W i)) (hWp : ∀ i m z, z + latticePoint b m ∈ W i ↔ z ∈ W i)
    (hcov : ∀ z, ∃ i, z ∈ W i) : ∃ δ > 0, ∀ z, ∃ i, ball z δ ⊆ W i := by
  set f : (J → ℝ) → E := fun x => ∑ j, x j • b j with hf
  have hfc : Continuous f := continuous_finsetSum _ fun j _ => (continuous_apply j).smul
    continuous_const
  have hK : IsCompact (f '' Icc 0 1) := isCompact_Icc.image hfc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hK hWo fun z _ => by
    obtain ⟨i, hi⟩ := hcov z
    exact mem_iUnion.2 ⟨i, hi⟩
  refine ⟨δ, hδ, fun z => ?_⟩
  set m : J → ℤ := fun j => ⌊b.repr z j⌋
  have hz0 : z - latticePoint b m ∈ f '' Icc 0 1 := by
    refine ⟨fun j => Int.fract (b.repr z j), ⟨fun j => Int.fract_nonneg _,
      fun j => (Int.fract_lt_one _).le⟩, ?_⟩
    simp only [hf, latticePoint, Int.fract, sub_smul, Finset.sum_sub_distrib, m]
    rw [b.sum_repr z]
  obtain ⟨i, hi⟩ := hball _ hz0
  refine ⟨i, fun w hw => ?_⟩
  have hw' : w - latticePoint b m ∈ W i := by
    apply hi
    rw [mem_ball, dist_eq_norm] at hw ⊢
    rwa [sub_sub_sub_cancel_right]
  have := (hWp i m (w - latticePoint b m)).2 hw'
  rwa [sub_add_cancel] at this

/-- For a periodic open cover, every box of a fine enough grid lies in a member of the cover. -/
theorem exists_gridBox_subset {ι : Type*} (b : Basis J ℝ E) {W : ι → Set E}
    (hWo : ∀ i, IsOpen (W i)) (hWp : ∀ i m z, z + latticePoint b m ∈ W i ↔ z ∈ W i)
    (hcov : ∀ z, ∃ i, z ∈ W i) : ∃ M : ℕ, 2 ≤ M ∧ ∀ k, ∃ i, gridBox b M k ⊆ W i := by
  obtain ⟨δ, hδ, hball⟩ := exists_ball_subset_of_periodic b hWo hWp hcov
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ j, ‖b j‖ + 1) / δ)
  refine ⟨max n 2, le_max_right _ _, fun k => ?_⟩
  have hM : max n 2 ≠ 0 := by omega
  obtain ⟨i, hi⟩ := hball (gridPoint b (max n 2) fun j => (k j : ℝ))
  refine ⟨i, (gridBox_subset_ball b hM k).trans ((ball_subset_ball ?_).trans hi)⟩
  have hMpos : (0 : ℝ) < (max n 2 : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  have hle : (n : ℝ) ≤ (max n 2 : ℕ) := by exact_mod_cast le_max_left _ _
  rw [div_le_iff₀ hMpos]
  rw [div_lt_iff₀ hδ] at hn
  nlinarith

end Boxes

section Bumps

open Real

/-- The smooth `M`-periodic function `t ↦ g(cos (2π t / M) - cos (5π / (4M)))` with
`g = expNegInvGlue`; it is positive exactly when `t` is within `5/8` of `M ℤ` (for `M ≥ 2`). -/
def bumpCos (M : ℕ) (t : ℝ) : ℝ :=
  expNegInvGlue (cos (2 * π * t / M) - cos (5 * π / (4 * M)))

theorem contDiff_bumpCos (M : ℕ) : ContDiff ℝ ∞ (bumpCos M) :=
  expNegInvGlue.contDiff.comp
    ((contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const _)).sub contDiff_const)

theorem bumpCos_nonneg (M : ℕ) (t : ℝ) : 0 ≤ bumpCos M t :=
  expNegInvGlue.nonneg _

theorem bumpCos_add_mul (M : ℕ) (t : ℝ) (n : ℤ) (hM : M ≠ 0) :
    bumpCos M (t + M * n) = bumpCos M t := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [bumpCos]
  rw [show 2 * π * (t + M * n) / M = 2 * π * t / M + n * (2 * π) by field_simp,
    cos_add_int_mul_two_pi]

theorem cos_gt_of_abs_le_half {M : ℕ} (hM : 2 ≤ M) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    cos (5 * π / (4 * M)) < cos (2 * π * s / M) := by
  have hMpos : (2 : ℝ) ≤ M := by exact_mod_cast hM
  rw [← cos_abs (2 * π * s / M)]
  apply cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_pos]
  · rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      abs_of_pos (by positivity : (0 : ℝ) < M),
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hMp : (0 : ℝ) < M := by linarith
    nlinarith [pi_pos, mul_pos pi_pos hMp, mul_le_mul_of_nonneg_left hs (mul_pos pi_pos hMp).le]

theorem bumpCos_pos {M : ℕ} (hM : 2 ≤ M) {s : ℝ} (hs : |s| ≤ 1 / 2) : 0 < bumpCos M s :=
  expNegInvGlue.pos_of_pos (sub_pos.2 (cos_gt_of_abs_le_half hM hs))

theorem exists_abs_sub_le_of_cos_ge {M : ℕ} (hM : 2 ≤ M) {t : ℝ}
    (h : cos (5 * π / (4 * M)) ≤ cos (2 * π * t / M)) : ∃ n : ℤ, |t - M * n| ≤ 5 / 8 := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨round (t / M), ?_⟩
  set s := t - M * round (t / M) with hs
  have hsM : |s| ≤ M / 2 := by
    have h1 := abs_sub_round (t / M)
    have e : s = M * (t / M - round (t / M)) := by rw [hs]; field_simp
    rw [e, abs_mul, abs_of_pos hMpos]
    nlinarith
  have hc : cos (2 * π * t / M) = cos (2 * π * |s| / M) := by
    rw [show 2 * π * t / M = 2 * π * s / M + (round (t / M) : ℤ) * (2 * π) by
      rw [hs]; field_simp; ring, cos_add_int_mul_two_pi]
    rw [← cos_abs (2 * π * s / M), abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      abs_of_pos hMpos]
  by_contra hlt
  replace hlt := not_le.mp hlt
  rw [hc] at h
  have : cos (2 * π * |s| / M) < cos (5 * π / (4 * M)) := by
    apply cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hMpos]
      nlinarith [pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) hMpos]
      have := mul_lt_mul_of_pos_left hlt (mul_pos pi_pos hMpos)
      nlinarith [pi_pos]
  linarith

/-- A smooth periodic bump: the product over `j` of `bumpCos M (M zⱼ - qⱼ)`. -/
def gridBump (b : Basis J ℝ E) (M : ℕ) (q : J → ℤ) (z : E) : ℝ :=
  ∏ j, bumpCos M (M * b.repr z j - q j)

theorem contDiff_gridBump (b : Basis J ℝ E) (M : ℕ) (q : J → ℤ) :
    ContDiff ℝ ∞ (gridBump b M q) := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  refine contDiff_prod fun j _ => (contDiff_bumpCos M).comp ?_
  exact (contDiff_const.mul (b.coord j).toContinuousLinearMap.contDiff).sub contDiff_const

theorem gridBump_nonneg (b : Basis J ℝ E) (M : ℕ) (q : J → ℤ) (z : E) : 0 ≤ gridBump b M q z :=
  Finset.prod_nonneg fun _ _ => bumpCos_nonneg M _

theorem isPeriodic_gridBump (b : Basis J ℝ E) {M : ℕ} (hM : M ≠ 0) (q : J → ℤ) :
    IsPeriodic b (gridBump b M q) := by
  intro m z
  simp only [gridBump, map_add, Finsupp.add_apply, repr_latticePoint]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show (M : ℝ) * (b.repr z j + m j) - q j = (M * b.repr z j - q j) + M * m j by ring,
    bumpCos_add_mul M _ _ hM]

/-- The grid representatives `q ∈ [0, M)^J`. -/
def gridReps [DecidableEq J] (M : ℕ) : Finset (J → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico 0 (M : ℤ)

/-- The bumps `gridBump b M q`, `q ∈ [0, M)^J`, have no common zero. -/
theorem exists_gridBump_pos [DecidableEq J] (b : Basis J ℝ E) {M : ℕ} (hM : 2 ≤ M) (z : E) :
    ∃ q ∈ gridReps M, 0 < gridBump b M q z := by
  have hM0 : (0 : ℤ) < M := by exact_mod_cast (by omega : 0 < M)
  set k : J → ℤ := fun j => round ((M : ℝ) * b.repr z j)
  refine ⟨fun j => k j % M, ?_, ?_⟩
  · rw [gridReps, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Ico]
    exact ⟨Int.emod_nonneg _ hM0.ne', Int.emod_lt_of_pos _ hM0⟩
  · refine Finset.prod_pos fun j _ => ?_
    have e : (M : ℝ) * b.repr z j - ((k j % M : ℤ) : ℝ) =
        ((M : ℝ) * b.repr z j - k j) + M * ((k j / M : ℤ) : ℝ) := by
      have h := Int.emod_add_mul_ediv (k j) M
      have h' : ((k j % M : ℤ) : ℝ) + (M : ℝ) * ((k j / M : ℤ) : ℝ) = k j := by
        exact_mod_cast h
      linarith
    rw [e, bumpCos_add_mul M _ _ (by omega)]
    exact bumpCos_pos hM (abs_sub_round _)

/-- The bump `gridBump b M q` vanishes outside a closed set contained in any set that contains
all the translates of `gridBox b M q` by the lattice. -/
theorem exists_isClosed_gridBump {b : Basis J ℝ E} {M : ℕ} (hM : 2 ≤ M) (q : J → ℤ)
    {S : Set E} (hS : ∀ m : J → ℤ, gridBox b M (q + (M : ℤ) • m) ⊆ S) :
    ∃ C : Set E, IsClosed C ∧ C ⊆ S ∧ ∀ z ∉ C, gridBump b M q z = 0 := by
  refine ⟨{z | ∀ j, cos (5 * π / (4 * M)) ≤ cos (2 * π * (M * b.repr z j - q j) / M)}, ?_, ?_, ?_⟩
  · have : {z : E | ∀ j, cos (5 * π / (4 * M)) ≤ cos (2 * π * (M * b.repr z j - q j) / M)} =
        ⋂ j, {z : E | cos (5 * π / (4 * M)) ≤ cos (2 * π * (M * b.repr z j - q j) / M)} := by
      ext z
      simp
    rw [this]
    refine isClosed_iInter fun j => isClosed_le continuous_const ?_
    exact continuous_cos.comp (((continuous_const.mul
      ((continuous_const.mul (continuous_repr_apply b j)).sub continuous_const))).div_const _)
  · intro z hz
    choose n hn using fun j => exists_abs_sub_le_of_cos_ge hM (hz j)
    apply hS n
    intro j
    have := hn j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    rw [show (M : ℝ) * b.repr z j - (q j + M * n j) = M * b.repr z j - q j - M * n j by ring]
    linarith
  · intro z hz
    simp only [mem_ofPred_eq, not_forall, not_le] at hz
    obtain ⟨j, hj⟩ := hz
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    exact expNegInvGlue.zero_of_nonpos (by linarith)

end Bumps

end Langlands.Analysis.PeriodicGrid
