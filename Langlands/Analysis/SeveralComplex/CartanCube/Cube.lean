import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-! # Closed cubes in `σ → ℂ` and their box thickenings

A *cube* in `σ → ℂ` is a product over the coordinates `k : σ` of closed axis-parallel rectangles
`[(lo k).re, (hi k).re] × [(lo k).im, (hi k).im]`, possibly degenerate. Its *box thickening*
`Q.thick δ` is the product of the open rectangles enlarged by `δ` on every side; this definition
applies to any coordinate type `σ` and any real `δ`. For finite `σ`, `Q.thick δ` is open
(`Cube.isOpen_thick`), contains `Q.toSet` for `δ > 0` (`Cube.toSet_subset_thick`), and lies in any
prescribed open set containing `Q.toSet` for some `δ > 0` (`Cube.exists_thick_subset`); so the sets
`Q.thick δ` with `δ > 0` form a neighbourhood basis of `Q.toSet`. For infinite `σ`, a nonempty
`Q.thick δ` has empty interior in the product topology, since every basic open set leaves some
coordinate unconstrained; so for `δ > 0` these sets are not neighbourhoods of the cube.

A *real cut* of `Q` in the coordinate `j` at a level `t` cuts the `j`-th rectangle along the
vertical line `re = t` into a left cube `Q.cutLeft j t` and a right cube `Q.cutRight j t`, which
meet along the slice `Q.slice j t`. The box thickenings of the two halves meet exactly in the box
thickening of the slice (`Cube.thick_cutLeft_inter_thick_cutRight`). -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open Set Metric

/-- A closed cube in `σ → ℂ`: the product over `k : σ` of the closed rectangles with lower left
corner `lo k` and upper right corner `hi k`. -/
structure Cube (σ : Type*) where
  /-- The lower left corners of the rectangles. -/
  lo : σ → ℂ
  /-- The upper right corners of the rectangles. -/
  hi : σ → ℂ
  re_le : ∀ k, (lo k).re ≤ (hi k).re
  im_le : ∀ k, (lo k).im ≤ (hi k).im

namespace Cube

variable {σ : Type*} (Q : Cube σ)

/-- The points of the cube. -/
def toSet : Set (σ → ℂ) :=
  {z | ∀ k, (Q.lo k).re ≤ (z k).re ∧ (z k).re ≤ (Q.hi k).re ∧
    (Q.lo k).im ≤ (z k).im ∧ (z k).im ≤ (Q.hi k).im}

/-- The box thickening of the cube by `δ`: the product of the open rectangles obtained by moving
every side of every rectangle outwards by `δ`. -/
def thick (δ : ℝ) : Set (σ → ℂ) :=
  {z | ∀ k, (Q.lo k).re - δ < (z k).re ∧ (z k).re < (Q.hi k).re + δ ∧
    (Q.lo k).im - δ < (z k).im ∧ (z k).im < (Q.hi k).im + δ}

/-- The closed box thickening of the cube by `δ`. -/
def cthick (δ : ℝ) : Set (σ → ℂ) :=
  {z | ∀ k, (Q.lo k).re - δ ≤ (z k).re ∧ (z k).re ≤ (Q.hi k).re + δ ∧
    (Q.lo k).im - δ ≤ (z k).im ∧ (z k).im ≤ (Q.hi k).im + δ}

theorem lo_mem : Q.lo ∈ Q.toSet := fun k => ⟨le_rfl, Q.re_le k, le_rfl, Q.im_le k⟩

theorem toSet_nonempty : Q.toSet.Nonempty := ⟨Q.lo, Q.lo_mem⟩

theorem toSet_eq_cthick_zero : Q.toSet = Q.cthick 0 := by
  ext z; simp [toSet, cthick]

theorem toSet_subset_thick {δ : ℝ} (hδ : 0 < δ) : Q.toSet ⊆ Q.thick δ := fun z hz k => by
  obtain ⟨h1, h2, h3, h4⟩ := hz k
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem thick_subset_cthick (δ : ℝ) : Q.thick δ ⊆ Q.cthick δ := fun z hz k => by
  obtain ⟨h1, h2, h3, h4⟩ := hz k
  exact ⟨h1.le, h2.le, h3.le, h4.le⟩

theorem cthick_subset_thick {δ δ' : ℝ} (h : δ < δ') : Q.cthick δ ⊆ Q.thick δ' := fun z hz k => by
  obtain ⟨h1, h2, h3, h4⟩ := hz k
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem thick_mono {δ δ' : ℝ} (h : δ ≤ δ') : Q.thick δ ⊆ Q.thick δ' := fun z hz k => by
  obtain ⟨h1, h2, h3, h4⟩ := hz k
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cthick_mono {δ δ' : ℝ} (h : δ ≤ δ') : Q.cthick δ ⊆ Q.cthick δ' := fun z hz k => by
  obtain ⟨h1, h2, h3, h4⟩ := hz k
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The cube obtained by moving every side of every rectangle outwards by `δ ≥ 0`. -/
def enlarge (δ : ℝ) (hδ : 0 ≤ δ) : Cube σ where
  lo := fun k => Q.lo k - (δ + δ * Complex.I)
  hi := fun k => Q.hi k + (δ + δ * Complex.I)
  re_le k := by simp; linarith [Q.re_le k]
  im_le k := by simp; linarith [Q.im_le k]

theorem toSet_enlarge {δ : ℝ} (hδ : 0 ≤ δ) : (Q.enlarge δ hδ).toSet = Q.cthick δ := by
  ext z; simp [enlarge, toSet, cthick]

theorem cthick_enlarge {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℝ) :
    (Q.enlarge δ hδ).cthick ρ = Q.cthick (δ + ρ) := by
  ext z
  simp only [enlarge, cthick, mem_ofPred_eq, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im,
    Complex.add_im, Complex.mul_im]
  refine forall_congr' fun k => ?_
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem thick_enlarge {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℝ) :
    (Q.enlarge δ hδ).thick ρ = Q.thick (δ + ρ) := by
  ext z
  simp only [enlarge, thick, mem_ofPred_eq, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im,
    Complex.add_im, Complex.mul_im]
  refine forall_congr' fun k => ?_
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The open rectangle forming the `k`-th factor of the box thickening `Q.thick δ`. -/
def thickFactor (δ : ℝ) (k : σ) : Set ℂ :=
  {w | (Q.lo k).re - δ < w.re ∧ w.re < (Q.hi k).re + δ ∧
    (Q.lo k).im - δ < w.im ∧ w.im < (Q.hi k).im + δ}

theorem thick_eq_pi (δ : ℝ) : Q.thick δ = univ.pi (Q.thickFactor δ) := by
  ext z; simp [thick, thickFactor]

theorem isOpen_thickFactor (δ : ℝ) (k : σ) : IsOpen (Q.thickFactor δ k) := by
  refine IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re) ?_
  refine IsOpen.inter (isOpen_lt Complex.continuous_re continuous_const) ?_
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem toSet_subset_cthick {δ : ℝ} (hδ : 0 ≤ δ) : Q.toSet ⊆ Q.cthick δ := by
  rw [toSet_eq_cthick_zero]; exact Q.cthick_mono hδ

variable [Fintype σ]

theorem isOpen_thick (δ : ℝ) : IsOpen (Q.thick δ) := by
  have : Q.thick δ = ⋂ k, ((fun z : σ → ℂ => (z k).re) ⁻¹' Ioo ((Q.lo k).re - δ) ((Q.hi k).re + δ)
      ∩ (fun z : σ → ℂ => (z k).im) ⁻¹' Ioo ((Q.lo k).im - δ) ((Q.hi k).im + δ)) := by
    ext z; simp [thick, and_assoc]
  rw [this]
  exact isOpen_iInter_of_finite fun k =>
    (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))

omit [Fintype σ] in
theorem isClosed_cthick (δ : ℝ) : IsClosed (Q.cthick δ) := by
  have : Q.cthick δ = ⋂ k, ((fun z : σ → ℂ => (z k).re) ⁻¹' Icc ((Q.lo k).re - δ) ((Q.hi k).re + δ)
      ∩ (fun z : σ → ℂ => (z k).im) ⁻¹' Icc ((Q.lo k).im - δ) ((Q.hi k).im + δ)) := by
    ext z; simp [cthick, and_assoc]
  rw [this]
  exact isClosed_iInter fun k =>
    (isClosed_Icc.preimage (by fun_prop)).inter (isClosed_Icc.preimage (by fun_prop))

theorem isBounded_cthick (δ : ℝ) : Bornology.IsBounded (Q.cthick δ) := by
  have hfin : (Set.univ : Set σ).Finite := Set.finite_univ
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ k, |(Q.lo k).re - δ| + |(Q.hi k).re + δ| + |(Q.lo k).im - δ| +
      |(Q.hi k).im + δ| ≤ R := by
    obtain ⟨R, hR⟩ := (hfin.image fun k => |(Q.lo k).re - δ| + |(Q.hi k).re + δ| +
      |(Q.lo k).im - δ| + |(Q.hi k).im + δ|).bddAbove
    exact ⟨R, fun k => hR ⟨k, trivial, rfl⟩⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max R 0, fun z hz => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (le_max_right R 0)).2 fun k => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hz k
  refine (Complex.norm_le_abs_re_add_abs_im (z k)).trans ?_
  have hre : |(z k).re| ≤ |(Q.lo k).re - δ| + |(Q.hi k).re + δ| := by
    rw [abs_le]; constructor <;> cases abs_cases ((Q.lo k).re - δ) <;>
      cases abs_cases ((Q.hi k).re + δ) <;> linarith
  have him : |(z k).im| ≤ |(Q.lo k).im - δ| + |(Q.hi k).im + δ| := by
    rw [abs_le]; constructor <;> cases abs_cases ((Q.lo k).im - δ) <;>
      cases abs_cases ((Q.hi k).im + δ) <;> linarith
  linarith [hR k, le_max_left R 0]

theorem isCompact_cthick (δ : ℝ) : IsCompact (Q.cthick δ) :=
  Metric.isCompact_of_isClosed_isBounded (Q.isClosed_cthick δ) (Q.isBounded_cthick δ)

theorem isCompact_toSet : IsCompact Q.toSet := by
  rw [toSet_eq_cthick_zero]; exact Q.isCompact_cthick 0

/-- The box thickenings form a neighbourhood basis of the cube. -/
theorem exists_thick_subset {U : Set (σ → ℂ)} (hU : IsOpen U) (hQU : Q.toSet ⊆ U) :
    ∃ δ > 0, Q.thick δ ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := Q.isCompact_toSet.exists_thickening_subset_open hU hQU
  refine ⟨δ / 2, by positivity, fun z hz => hδU ?_⟩
  -- clamp `z` coordinatewise into the cube
  set q : σ → ℂ := fun k => ⟨max (Q.lo k).re (min (z k).re (Q.hi k).re),
    max (Q.lo k).im (min (z k).im (Q.hi k).im)⟩
  have hq : q ∈ Q.toSet := fun k => by
    simp only [q]
    refine ⟨le_max_left _ _, max_le (Q.re_le k) (min_le_right _ _), le_max_left _ _,
      max_le (Q.im_le k) (min_le_right _ _)⟩
  refine Metric.mem_thickening_iff.2 ⟨q, hq, ?_⟩
  rw [dist_pi_lt_iff hδ]
  intro k
  obtain ⟨h1, h2, h3, h4⟩ := hz k
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have hre : |(z k - q k).re| < δ / 2 := by
    simp only [Complex.sub_re, q, abs_lt]
    constructor
    · rcases le_total (z k).re (Q.hi k).re with h | h
      · rw [min_eq_left h]; rcases le_total (Q.lo k).re (z k).re with h' | h'
        · rw [max_eq_right h']; linarith
        · rw [max_eq_left h']; linarith
      · rw [min_eq_right h, max_eq_right (Q.re_le k)]; linarith
    · rcases le_total (z k).re (Q.hi k).re with h | h
      · rw [min_eq_left h]; rcases le_total (Q.lo k).re (z k).re with h' | h'
        · rw [max_eq_right h']; linarith
        · rw [max_eq_left h']; linarith
      · rw [min_eq_right h, max_eq_right (Q.re_le k)]; linarith
  have him : |(z k - q k).im| < δ / 2 := by
    simp only [Complex.sub_im, q, abs_lt]
    constructor
    · rcases le_total (z k).im (Q.hi k).im with h | h
      · rw [min_eq_left h]; rcases le_total (Q.lo k).im (z k).im with h' | h'
        · rw [max_eq_right h']; linarith
        · rw [max_eq_left h']; linarith
      · rw [min_eq_right h, max_eq_right (Q.im_le k)]; linarith
    · rcases le_total (z k).im (Q.hi k).im with h | h
      · rw [min_eq_left h]; rcases le_total (Q.lo k).im (z k).im with h' | h'
        · rw [max_eq_right h']; linarith
        · rw [max_eq_left h']; linarith
      · rw [min_eq_right h, max_eq_right (Q.im_le k)]; linarith
  linarith

end Cube

/-! ### Real cuts -/

namespace Cube

variable {σ : Type*} [DecidableEq σ] (Q : Cube σ) (j : σ) (t : ℝ)

/-- The left half of the cube cut by the line `re z_j = t`. -/
def cutLeft (ht : t ≤ (Q.hi j).re) (ht' : (Q.lo j).re ≤ t) : Cube σ where
  lo := Q.lo
  hi := Function.update Q.hi j ⟨t, (Q.hi j).im⟩
  re_le k := by
    by_cases hk : k = j
    · subst hk; simpa using ht'
    · simpa [Function.update_of_ne hk] using Q.re_le k
  im_le k := by
    by_cases hk : k = j
    · subst hk; simpa using Q.im_le k
    · simpa [Function.update_of_ne hk] using Q.im_le k

/-- The right half of the cube cut by the line `re z_j = t`. -/
def cutRight (ht : t ≤ (Q.hi j).re) (ht' : (Q.lo j).re ≤ t) : Cube σ where
  lo := Function.update Q.lo j ⟨t, (Q.lo j).im⟩
  hi := Q.hi
  re_le k := by
    by_cases hk : k = j
    · subst hk; simpa using ht
    · simpa [Function.update_of_ne hk] using Q.re_le k
  im_le k := by
    by_cases hk : k = j
    · subst hk; simpa using Q.im_le k
    · simpa [Function.update_of_ne hk] using Q.im_le k

/-- The slice `re z_j = t` of the cube. -/
def slice (t : ℝ) : Cube σ where
  lo := Function.update Q.lo j ⟨t, (Q.lo j).im⟩
  hi := Function.update Q.hi j ⟨t, (Q.hi j).im⟩
  re_le k := by
    by_cases hk : k = j
    · subst hk; simp
    · simpa [Function.update_of_ne hk] using Q.re_le k
  im_le k := by
    by_cases hk : k = j
    · subst hk; simpa using Q.im_le k
    · simpa [Function.update_of_ne hk] using Q.im_le k

variable {Q j t}

/-- Membership in a box thickening of a cut piece, coordinate by coordinate. -/
theorem mem_thick_cutLeft {ht : t ≤ (Q.hi j).re} {ht' : (Q.lo j).re ≤ t} {δ : ℝ}
    {z : σ → ℂ} : z ∈ (Q.cutLeft j t ht ht').thick δ ↔ z ∈ Q.thick δ ∧ (z j).re < t + δ := by
  constructor
  · intro hz
    refine ⟨fun k => ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hz k
      by_cases hk : k = j
      · subst hk; simp [cutLeft] at h1 h2 h3 h4; exact ⟨h1, by linarith, h3, h4⟩
      · simp [cutLeft, Function.update_of_ne hk] at h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    · have := (hz j).2.1; simpa [cutLeft] using this
  · rintro ⟨hz, hj⟩ k
    obtain ⟨h1, h2, h3, h4⟩ := hz k
    by_cases hk : k = j
    · subst hk; simp [cutLeft]; exact ⟨h1, hj, h3, h4⟩
    · simp [cutLeft, Function.update_of_ne hk]; exact ⟨h1, h2, h3, h4⟩

theorem mem_thick_cutRight {ht : t ≤ (Q.hi j).re} {ht' : (Q.lo j).re ≤ t} {δ : ℝ}
    {z : σ → ℂ} : z ∈ (Q.cutRight j t ht ht').thick δ ↔ z ∈ Q.thick δ ∧ t - δ < (z j).re := by
  constructor
  · intro hz
    refine ⟨fun k => ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hz k
      by_cases hk : k = j
      · subst hk; simp [cutRight] at h1 h2 h3 h4; exact ⟨by linarith, h2, h3, h4⟩
      · simp [cutRight, Function.update_of_ne hk] at h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    · have := (hz j).1; simpa [cutRight] using this
  · rintro ⟨hz, hj⟩ k
    obtain ⟨h1, h2, h3, h4⟩ := hz k
    by_cases hk : k = j
    · subst hk; simp [cutRight]; exact ⟨hj, h2, h3, h4⟩
    · simp [cutRight, Function.update_of_ne hk]; exact ⟨h1, h2, h3, h4⟩

theorem mem_thick_slice {δ : ℝ} {z : σ → ℂ} (ht : t ≤ (Q.hi j).re)
    (ht' : (Q.lo j).re ≤ t) :
    z ∈ (Q.slice j t).thick δ ↔ z ∈ Q.thick δ ∧ t - δ < (z j).re ∧ (z j).re < t + δ := by
  constructor
  · intro hz
    refine ⟨fun k => ?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hz k
      by_cases hk : k = j
      · subst hk; simp [slice] at h1 h2 h3 h4; exact ⟨by linarith, by linarith, h3, h4⟩
      · simp [slice, Function.update_of_ne hk] at h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    · have := (hz j).1; simpa [slice] using this
    · have := (hz j).2.1; simpa [slice] using this
  · rintro ⟨hz, hj, hj'⟩ k
    obtain ⟨h1, h2, h3, h4⟩ := hz k
    by_cases hk : k = j
    · subst hk; simp [slice]; exact ⟨hj, hj', h3, h4⟩
    · simp [slice, Function.update_of_ne hk]; exact ⟨h1, h2, h3, h4⟩

theorem thick_cutLeft_inter_thick_cutRight {δ : ℝ} (ht : t ≤ (Q.hi j).re)
    (ht' : (Q.lo j).re ≤ t) :
    (Q.cutLeft j t ht ht').thick δ ∩ (Q.cutRight j t ht ht').thick δ = (Q.slice j t).thick δ := by
  ext z
  rw [mem_inter_iff, mem_thick_cutLeft, mem_thick_cutRight, mem_thick_slice ht ht']
  tauto

theorem mem_toSet_cutLeft {ht : t ≤ (Q.hi j).re} {ht' : (Q.lo j).re ≤ t} {z : σ → ℂ} :
    z ∈ (Q.cutLeft j t ht ht').toSet ↔ z ∈ Q.toSet ∧ (z j).re ≤ t := by
  constructor
  · intro hz
    refine ⟨fun k => ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hz k
      by_cases hk : k = j
      · subst hk; simp [cutLeft] at h1 h2 h3 h4; exact ⟨h1, by linarith, h3, h4⟩
      · simp [cutLeft, Function.update_of_ne hk] at h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    · have := (hz j).2.1; simpa [cutLeft] using this
  · rintro ⟨hz, hj⟩ k
    obtain ⟨h1, h2, h3, h4⟩ := hz k
    by_cases hk : k = j
    · subst hk; simp [cutLeft]; exact ⟨h1, hj, h3, h4⟩
    · simp [cutLeft, Function.update_of_ne hk]; exact ⟨h1, h2, h3, h4⟩

theorem mem_toSet_cutRight {ht : t ≤ (Q.hi j).re} {ht' : (Q.lo j).re ≤ t} {z : σ → ℂ} :
    z ∈ (Q.cutRight j t ht ht').toSet ↔ z ∈ Q.toSet ∧ t ≤ (z j).re := by
  constructor
  · intro hz
    refine ⟨fun k => ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hz k
      by_cases hk : k = j
      · subst hk; simp [cutRight] at h1 h2 h3 h4; exact ⟨by linarith, h2, h3, h4⟩
      · simp [cutRight, Function.update_of_ne hk] at h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    · have := (hz j).1; simpa [cutRight] using this
  · rintro ⟨hz, hj⟩ k
    obtain ⟨h1, h2, h3, h4⟩ := hz k
    by_cases hk : k = j
    · subst hk; simp [cutRight]; exact ⟨hj, h2, h3, h4⟩
    · simp [cutRight, Function.update_of_ne hk]; exact ⟨h1, h2, h3, h4⟩

theorem mem_toSet_slice {z : σ → ℂ} (ht : t ≤ (Q.hi j).re) (ht' : (Q.lo j).re ≤ t) :
    z ∈ (Q.slice j t).toSet ↔ z ∈ Q.toSet ∧ (z j).re = t := by
  constructor
  · intro hz
    refine ⟨fun k => ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hz k
      by_cases hk : k = j
      · subst hk; simp [slice] at h1 h2 h3 h4; exact ⟨by linarith, by linarith, h3, h4⟩
      · simp [slice, Function.update_of_ne hk] at h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    · have h1 := (hz j).1; have h2 := (hz j).2.1; simp [slice] at h1 h2; linarith
  · rintro ⟨hz, hj⟩ k
    obtain ⟨h1, h2, h3, h4⟩ := hz k
    by_cases hk : k = j
    · subst hk; simp [slice]; exact ⟨hj.ge, hj.le, h3, h4⟩
    · simp [slice, Function.update_of_ne hk]; exact ⟨h1, h2, h3, h4⟩

theorem toSet_cutLeft_inter_toSet_cutRight (ht : t ≤ (Q.hi j).re) (ht' : (Q.lo j).re ≤ t) :
    (Q.cutLeft j t ht ht').toSet ∩ (Q.cutRight j t ht ht').toSet = (Q.slice j t).toSet := by
  ext z
  rw [mem_inter_iff, mem_toSet_cutLeft, mem_toSet_cutRight, mem_toSet_slice ht ht']
  constructor
  · rintro ⟨⟨h, h1⟩, -, h2⟩; exact ⟨h, le_antisymm h1 h2⟩
  · rintro ⟨h, h1⟩; exact ⟨⟨h, h1.le⟩, h, h1.ge⟩

theorem thick_slice_subset (ht : t ≤ (Q.hi j).re) (ht' : (Q.lo j).re ≤ t) (δ : ℝ) :
    (Q.slice j t).thick δ ⊆ Q.thick δ := fun z hz k => by
  obtain ⟨h, h1, h2⟩ := (mem_thick_slice ht ht').1 hz
  exact h k

theorem thick_cutLeft_subset {ht : t ≤ (Q.hi j).re} {ht' : (Q.lo j).re ≤ t} (δ : ℝ) :
    (Q.cutLeft j t ht ht').thick δ ⊆ Q.thick δ := fun _ hz => (mem_thick_cutLeft.1 hz).1

theorem thick_cutRight_subset {ht : t ≤ (Q.hi j).re} {ht' : (Q.lo j).re ≤ t} (δ : ℝ) :
    (Q.cutRight j t ht ht').thick δ ⊆ Q.thick δ := fun _ hz => (mem_thick_cutRight.1 hz).1

theorem toSet_cutLeft_subset {ht : t ≤ (Q.hi j).re} {ht' : (Q.lo j).re ≤ t} :
    (Q.cutLeft j t ht ht').toSet ⊆ Q.toSet := fun _ hz => (mem_toSet_cutLeft.1 hz).1

theorem toSet_cutRight_subset {ht : t ≤ (Q.hi j).re} {ht' : (Q.lo j).re ≤ t} :
    (Q.cutRight j t ht ht').toSet ⊆ Q.toSet := fun _ hz => (mem_toSet_cutRight.1 hz).1

end Cube

/-! ### Imaginary cuts -/

namespace Cube

variable {σ : Type*} [DecidableEq σ] (Q : Cube σ) (j : σ) (t : ℝ)

/-- The lower half of the cube cut by the line `im z_j = t`. -/
def cutLow (ht : t ≤ (Q.hi j).im) (ht' : (Q.lo j).im ≤ t) : Cube σ where
  lo := Q.lo
  hi := Function.update Q.hi j ⟨(Q.hi j).re, t⟩
  re_le k := by
    by_cases hk : k = j
    · subst hk; simpa using Q.re_le k
    · simpa [Function.update_of_ne hk] using Q.re_le k
  im_le k := by
    by_cases hk : k = j
    · subst hk; simpa using ht'
    · simpa [Function.update_of_ne hk] using Q.im_le k

/-- The upper half of the cube cut by the line `im z_j = t`. -/
def cutHigh (ht : t ≤ (Q.hi j).im) (ht' : (Q.lo j).im ≤ t) : Cube σ where
  lo := Function.update Q.lo j ⟨(Q.lo j).re, t⟩
  hi := Q.hi
  re_le k := by
    by_cases hk : k = j
    · subst hk; simpa using Q.re_le k
    · simpa [Function.update_of_ne hk] using Q.re_le k
  im_le k := by
    by_cases hk : k = j
    · subst hk; simpa using ht
    · simpa [Function.update_of_ne hk] using Q.im_le k

/-- The cube rotated in the coordinate `j` by multiplication with `-i`, which turns imaginary
parts in the `j`-th coordinate into real parts. -/
def rot : Cube σ where
  lo := Function.update Q.lo j ⟨(Q.lo j).im, -(Q.hi j).re⟩
  hi := Function.update Q.hi j ⟨(Q.hi j).im, -(Q.lo j).re⟩
  re_le k := by
    by_cases hk : k = j
    · subst hk; simpa using Q.im_le k
    · simpa [Function.update_of_ne hk] using Q.re_le k
  im_le k := by
    by_cases hk : k = j
    · subst hk; simpa using Q.re_le k
    · simpa [Function.update_of_ne hk] using Q.im_le k

variable {Q j t}

theorem mem_toSet_cutLow {ht : t ≤ (Q.hi j).im} {ht' : (Q.lo j).im ≤ t} {z : σ → ℂ} :
    z ∈ (Q.cutLow j t ht ht').toSet ↔ z ∈ Q.toSet ∧ (z j).im ≤ t := by
  constructor
  · intro hz
    refine ⟨fun k => ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hz k
      by_cases hk : k = j
      · subst hk; simp [cutLow] at h1 h2 h3 h4; exact ⟨h1, h2, h3, by linarith⟩
      · simp [cutLow, Function.update_of_ne hk] at h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    · have := (hz j).2.2.2; simpa [cutLow] using this
  · rintro ⟨hz, hj⟩ k
    obtain ⟨h1, h2, h3, h4⟩ := hz k
    by_cases hk : k = j
    · subst hk; simp [cutLow]; exact ⟨h1, h2, h3, hj⟩
    · simp [cutLow, Function.update_of_ne hk]; exact ⟨h1, h2, h3, h4⟩

theorem mem_toSet_cutHigh {ht : t ≤ (Q.hi j).im} {ht' : (Q.lo j).im ≤ t} {z : σ → ℂ} :
    z ∈ (Q.cutHigh j t ht ht').toSet ↔ z ∈ Q.toSet ∧ t ≤ (z j).im := by
  constructor
  · intro hz
    refine ⟨fun k => ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hz k
      by_cases hk : k = j
      · subst hk; simp [cutHigh] at h1 h2 h3 h4; exact ⟨h1, h2, by linarith, h4⟩
      · simp [cutHigh, Function.update_of_ne hk] at h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    · have := (hz j).2.2.1; simpa [cutHigh] using this
  · rintro ⟨hz, hj⟩ k
    obtain ⟨h1, h2, h3, h4⟩ := hz k
    by_cases hk : k = j
    · subst hk; simp [cutHigh]; exact ⟨h1, h2, hj, h4⟩
    · simp [cutHigh, Function.update_of_ne hk]; exact ⟨h1, h2, h3, h4⟩

theorem mem_toSet_rot {z : σ → ℂ} :
    z ∈ (Q.rot j).toSet ↔ Function.update z j (Complex.I * z j) ∈ Q.toSet := by
  constructor
  · intro hz k
    obtain ⟨h1, h2, h3, h4⟩ := hz k
    by_cases hk : k = j
    · subst hk
      simp [rot] at h1 h2 h3 h4
      simp only [Function.update_self, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.mul_im, zero_mul, one_mul, zero_sub, zero_add]
      exact ⟨by linarith, by linarith, h1, h2⟩
    · simp only [rot, Function.update_of_ne hk] at h1 h2 h3 h4 ⊢
      exact ⟨h1, h2, h3, h4⟩
  · intro hz k
    obtain ⟨h1, h2, h3, h4⟩ := hz k
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.mul_im, zero_mul, one_mul, zero_sub, zero_add] at h1 h2 h3 h4
      simp [rot]
      exact ⟨h3, h4, by linarith, by linarith⟩
    · simp only [rot, Function.update_of_ne hk] at h1 h2 h3 h4 ⊢
      exact ⟨h1, h2, h3, h4⟩

end Cube

end Langlands.Analysis.SeveralComplex.CartanCube
