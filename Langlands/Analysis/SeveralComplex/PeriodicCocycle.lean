import Langlands.Analysis.SeveralComplex.LeviForm
import Langlands.Analysis.PeriodicGrid

/-! # Periodic holomorphic cocycles: metrics and unitary trivializations

Let `V` be a finite-dimensional complex normed space and `Λ ⊂ V` the lattice spanned by a real
basis `b`. A `PeriodicCocycle b ι` is a `Λ`-periodic open cover `W` of `V` together with
nonvanishing holomorphic transition functions `G i j` on `W i ∩ W j` satisfying the cocycle
identity `G i j * G j k = G i k`, each `G i j` being `Λ`-periodic. It is the pullback to `V`
of the transition data of a holomorphic line bundle on the torus `V / Λ`, written with
respect to local frames: a frame `e i` on `W i` and `e j = G i j • e i`.

This module proves two steps of the classical analytic proof of the Appell–Humbert theorem:

* `PeriodicCocycle.exists_metric`: there are smooth positive periodic functions `φ i` on `W i`
  with `φ j = ‖G i j‖² φ i`, that is, a smooth hermitian metric on the line bundle on `V / Λ`
  (the sum of the local metrics `‖G (σ q) i‖²` weighted by the nonnegative periodic bump
  functions `gridBump b M q`, which have no common zero).
* `PeriodicCocycle.exists_unitary_trivialization`: if real `C²` functions `p i` on `W i` have
  vanishing Levi form and satisfy `p j = p i + log ‖G i j‖²`, then there are nonvanishing
  holomorphic `c i` on `W i` with `c j = G i j * c i` and `‖c i‖² = exp (p i)`. This is the
  triviality of a flat unitary bundle on the simply connected space `V`, proved with a grid
  of small convex boxes: on each box the pluriharmonic function `p / 2` is the real part of a
  holomorphic function (`exists_differentiableOn_re_eq`), two such local solutions differ on
  the (convex) intersection of two boxes by a unimodular constant (maximum modulus
  principle), and the resulting constant cocycle of the grid is a coboundary
  (`Langlands.Combinatorics.GridCocycle.IsCocycle.exists_eq_inv_mul`). -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology Complex
open Langlands.Analysis.PeriodicFourier Langlands.Analysis.PeriodicGrid
open Langlands.Combinatorics.GridCocycle (Adj IsCocycle adj_refl)
open scoped ContDiff

namespace Langlands.Analysis.SeveralComplex

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {J : Type*} [Fintype J]

/-- A holomorphic multiplicative cocycle on a `Λ`-periodic open cover of `V` with `Λ`-periodic
transition functions, where `Λ` is the lattice spanned by the real basis `b`. -/
structure PeriodicCocycle (b : Module.Basis J ℝ V) (ι : Type*) where
  /-- The open sets of the cover. -/
  W : ι → Set V
  /-- The transition functions. -/
  G : ι → ι → V → ℂ
  isOpen_W : ∀ i, IsOpen (W i)
  mem_W_add : ∀ i m z, z + latticePoint b m ∈ W i ↔ z ∈ W i
  exists_mem_W : ∀ z, ∃ i, z ∈ W i
  differentiableOn_G : ∀ i j, DifferentiableOn ℂ (G i j) (W i ∩ W j)
  G_ne_zero : ∀ i j z, z ∈ W i → z ∈ W j → G i j z ≠ 0
  G_mul : ∀ i j k z, z ∈ W i → z ∈ W j → z ∈ W k → G i j z * G j k z = G i k z
  isPeriodic_G : ∀ i j, IsPeriodic b (G i j)

namespace PeriodicCocycle

variable {b : Module.Basis J ℝ V} {ι : Type*} (D : PeriodicCocycle b ι)

omit [FiniteDimensional ℂ V] in
include D in
theorem exists_gridBox_subset_W : ∃ M : ℕ, 2 ≤ M ∧ ∀ k, ∃ i, gridBox b M k ⊆ D.W i :=
  exists_gridBox_subset b D.isOpen_W D.mem_W_add D.exists_mem_W

omit [FiniteDimensional ℂ V] in
/-- If a box lies in `W i`, so do all its translates by the lattice. -/
theorem gridBox_add_subset {M : ℕ} {q : J → ℤ} {i : ι} (h : gridBox b M q ⊆ D.W i)
    (m : J → ℤ) : gridBox b M (q + (M : ℤ) • m) ⊆ D.W i := by
  intro z hz
  have h1 : z - latticePoint b m + latticePoint b m ∈ gridBox b M (q + (M : ℤ) • m) := by
    rwa [sub_add_cancel]
  rw [gridBox_add_latticePoint] at h1
  have h2 := (D.mem_W_add i m _).2 (h h1)
  rwa [sub_add_cancel] at h2

omit [FiniteDimensional ℂ V] in
theorem G_self {i : ι} {z : V} (hz : z ∈ D.W i) : D.G i i z = 1 := by
  have h := D.G_mul i i i z hz hz hz
  have h0 := D.G_ne_zero i i z hz hz
  exact (mul_eq_right₀ h0).1 h

theorem contDiffAt_norm_sq_G {i j : ι} {z : V} (hi : z ∈ D.W i) (hj : z ∈ D.W j) :
    ContDiffAt ℝ ∞ (fun w => ‖D.G i j w‖ ^ 2) z :=
  (contDiffAt_real_of_differentiableOn ((D.isOpen_W i).inter (D.isOpen_W j))
    (D.differentiableOn_G i j) ⟨hi, hj⟩).norm_sq ℂ

/-- **Hermitian metrics.** There are smooth positive `Λ`-periodic functions `φ i` on `W i`
with `φ j = ‖G i j‖² φ i` on `W i ∩ W j`. -/
theorem exists_metric : ∃ φ : ι → V → ℝ, (∀ i, ContDiffOn ℝ ∞ (φ i) (D.W i)) ∧
    (∀ i, ∀ z ∈ D.W i, 0 < φ i z) ∧ (∀ i, IsPeriodic b (φ i)) ∧
    ∀ i j, ∀ z ∈ D.W i, z ∈ D.W j → φ j z = ‖D.G i j z‖ ^ 2 * φ i z := by
  classical
  obtain ⟨M, hM, hbox⟩ := D.exists_gridBox_subset_W
  choose σ hσ using hbox
  choose C hCc hCW hC0 using fun q => exists_isClosed_gridBump hM q (D.gridBox_add_subset (hσ q))
  have hM0 : M ≠ 0 := by omega
  -- a point where the `q`-th bump does not vanish lies in `W (σ q)`
  have hmem : ∀ q z, gridBump b M q z ≠ 0 → z ∈ D.W (σ q) := fun q z hz =>
    hCW q (by_contra fun h => hz (hC0 q z h))
  refine ⟨fun i z => ∑ q ∈ gridReps M, gridBump b M q z * ‖D.G (σ q) i z‖ ^ 2,
    fun i => ?_, fun i z hz => ?_, fun i => ?_, fun i j z hi hj => ?_⟩
  · refine ContDiffOn.sum fun q _ => ?_
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hzC : z ∈ C q
    · exact (contDiff_gridBump b M q).contDiffAt.mul (D.contDiffAt_norm_sq_G (hCW q hzC) hz)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hCc q).isOpen_compl.mem_nhds hzC] with w hw
      rw [hC0 q w hw, zero_mul]
  · obtain ⟨q, hq, hpos⟩ := exists_gridBump_pos b hM z
    refine Finset.sum_pos' (fun q _ => mul_nonneg (gridBump_nonneg b M q z) (sq_nonneg _))
      ⟨q, hq, ?_⟩
    have hzq := hmem q z hpos.ne'
    exact mul_pos hpos (pow_pos (norm_pos_iff.2 (D.G_ne_zero _ _ z hzq hz)) 2)
  · intro m z
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [isPeriodic_gridBump b hM0 q m z, D.isPeriodic_G (σ q) i m z]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : gridBump b M q z = 0
    · rw [hq]
      ring
    · rw [← D.G_mul (σ q) i j z (hmem q z hq) hi hj, norm_mul, mul_pow]
      ring

omit [FiniteDimensional ℂ V] in
/-- **Unitary trivialization of a flat cocycle.** Let `p i` be real `C²` functions on `W i`
with vanishing Levi form and `p j = p i + log ‖G i j‖²` on `W i ∩ W j`. Then there are
nonvanishing holomorphic functions `c i` on `W i` with `c j = G i j * c i` and
`‖c i‖² = exp (p i)`. -/
theorem exists_unitary_trivialization (p : ι → V → ℝ)
    (hp : ∀ i, ContDiffOn ℝ 2 (p i) (D.W i)) (hL : ∀ i, ∀ z ∈ D.W i, leviForm (p i) z = 0)
    (hpG : ∀ i j, ∀ z ∈ D.W i, z ∈ D.W j → p j z = p i z + Real.log (‖D.G i j z‖ ^ 2)) :
    ∃ c : ι → V → ℂ, (∀ i, DifferentiableOn ℂ (c i) (D.W i)) ∧
      (∀ i, ∀ z ∈ D.W i, c i z ≠ 0) ∧
      (∀ i j, ∀ z ∈ D.W i, z ∈ D.W j → c j z = D.G i j z * c i z) ∧
      ∀ i, ∀ z ∈ D.W i, ‖c i z‖ ^ 2 = Real.exp (p i z) := by
  classical
  obtain ⟨M, hM, hbox⟩ := D.exists_gridBox_subset_W
  choose σ hσ using hbox
  have hM0 : M ≠ 0 := by omega
  -- local holomorphic functions with prescribed norm on the boxes
  have hloc : ∀ k, ∃ g : V → ℂ, DifferentiableOn ℂ g (gridBox b M k) ∧
      ∀ z ∈ gridBox b M k, (g z).re = p (σ k) z := fun k =>
    exists_differentiableOn_re_eq (convex_gridBox b M k) (isOpen_gridBox b M k)
      ((hp (σ k)).mono (hσ k)) fun z hz => hL (σ k) z (hσ k hz)
  choose g hgd hgre using hloc
  set h : (J → ℤ) → V → ℂ := fun k z => Complex.exp (g k z / 2) with hh
  have hhd : ∀ k, DifferentiableOn ℂ (h k) (gridBox b M k) := by
    intro k
    have : DifferentiableOn ℂ (fun z => g k z / 2) (gridBox b M k) := by
      simpa only [div_eq_mul_inv] using (hgd k).mul_const (2⁻¹ : ℂ)
    exact this.cexp
  have hh0 : ∀ k z, h k z ≠ 0 := fun k z => Complex.exp_ne_zero _
  have hhn : ∀ k, ∀ z ∈ gridBox b M k, ‖h k z‖ ^ 2 = Real.exp (p (σ k) z) := by
    intro k z hz
    rw [hh, Complex.norm_exp, ← Real.exp_nat_mul, div_ofNat_re, hgre k z hz]
    congr 1
    push_cast
    ring
  have hGpos : ∀ i j, ∀ z ∈ D.W i, z ∈ D.W j → 0 < ‖D.G i j z‖ ^ 2 := fun i j z hi hj =>
    pow_pos (norm_pos_iff.2 (D.G_ne_zero i j z hi hj)) 2
  -- the comparison of two local solutions
  set r : (J → ℤ) → (J → ℤ) → V → ℂ := fun k k' z =>
    h k' z / (D.G (σ k) (σ k') z * h k z) with hr
  have hrn : ∀ k k', ∀ z ∈ gridBox b M k ∩ gridBox b M k', ‖r k k' z‖ = 1 := by
    rintro k k' z ⟨hz, hz'⟩
    have hG := D.G_ne_zero (σ k) (σ k') z (hσ k hz) (hσ k' hz')
    have e2 : ‖h k' z‖ ^ 2 = ‖D.G (σ k) (σ k') z * h k z‖ ^ 2 := by
      rw [hhn k' z hz', norm_mul, mul_pow, hhn k z hz, hpG _ _ z (hσ k hz) (hσ k' hz'),
        Real.exp_add, Real.exp_log (hGpos _ _ z (hσ k hz) (hσ k' hz'))]
      ring
    have e : ‖h k' z‖ = ‖D.G (σ k) (σ k') z * h k z‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e2
    rw [hr]
    dsimp only
    rw [norm_div, e]
    exact div_self (norm_ne_zero_iff.2 (mul_ne_zero hG (hh0 k z)))
  have hrd : ∀ k k', DifferentiableOn ℂ (r k k') (gridBox b M k ∩ gridBox b M k') := by
    intro k k'
    have hX : DifferentiableOn ℂ (fun z => D.G (σ k) (σ k') z * h k z)
        (gridBox b M k ∩ gridBox b M k') :=
      ((D.differentiableOn_G (σ k) (σ k')).mono
        (fun z hz => ⟨hσ k hz.1, hσ k' hz.2⟩)).mul ((hhd k).mono inter_subset_left)
    have hX0 : ∀ z ∈ gridBox b M k ∩ gridBox b M k', D.G (σ k) (σ k') z * h k z ≠ 0 := by
      rintro z ⟨hz, hz'⟩
      exact mul_ne_zero (D.G_ne_zero _ _ z (hσ k hz) (hσ k' hz')) (hh0 k z)
    have := ((hhd k').mono inter_subset_right).mul (hX.fun_inv hX0)
    simp only [hr, div_eq_mul_inv]
    exact this
  -- by the maximum modulus principle, the comparison is constant on the intersection
  have hrc : ∀ k k', ∀ z ∈ gridBox b M k ∩ gridBox b M k',
      ∀ z' ∈ gridBox b M k ∩ gridBox b M k', r k k' z = r k k' z' := by
    intro k k' z hz z' hz'
    have hU : IsOpen (gridBox b M k ∩ gridBox b M k') :=
      (isOpen_gridBox b M k).inter (isOpen_gridBox b M k')
    have hc : IsPreconnected (gridBox b M k ∩ gridBox b M k') :=
      ((convex_gridBox b M k).inter (convex_gridBox b M k')).isPreconnected
    have hmax : IsMaxOn (norm ∘ r k k') (gridBox b M k ∩ gridBox b M k') z' :=
      isMaxOn_iff.2 fun w hw => by
        simp only [Function.comp_apply]
        rw [hrn k k' w hw, hrn k k' z' hz']
    exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hc hU (hrd k k') hz' hmax hz
  -- the constant cocycle of the grid
  set P : (J → ℤ) → (J → ℤ) → (J → ℤ) → V := fun k k' k'' =>
    gridPoint b M (fun j => ((k j : ℝ) + k' j + k'' j) / 3) with hP
  have hPmem : ∀ k k', Adj k k' → P k k' k' ∈ gridBox b M k ∩ gridBox b M k' := fun k k' hk =>
    (centroid_mem_gridBox_inter b hM0 hk (adj_refl k') hk).1
  let γ : (J → ℤ) → (J → ℤ) → Circle := fun k k' =>
    if hk : Adj k k' then ⟨r k k' (P k k' k'), mem_sphere_zero_iff_norm.2 (hrn k k' _ (hPmem k k' hk))⟩
    else 1
  have hγ : ∀ k k', Adj k k' → ∀ z ∈ gridBox b M k ∩ gridBox b M k', (γ k k' : ℂ) = r k k' z := by
    intro k k' hk z hz
    simp only [γ, hk, ↓reduceDIte]
    exact hrc k k' _ (hPmem k k' hk) z hz
  have hcoc : IsCocycle γ := by
    intro k k' k'' h₁ h₂ h₃
    have h0 := centroid_mem_gridBox_inter b hM0 h₁ h₂ h₃
    set z0 := P k k' k''
    have hz : z0 ∈ gridBox b M k := h0.1.1
    have hz' : z0 ∈ gridBox b M k' := h0.1.2
    have hz'' : z0 ∈ gridBox b M k'' := h0.2
    apply Circle.ext
    rw [Circle.coe_mul, hγ k k'' h₃ z0 ⟨hz, hz''⟩, hγ k k' h₁ z0 ⟨hz, hz'⟩,
      hγ k' k'' h₂ z0 ⟨hz', hz''⟩, hr]
    dsimp only
    have e := D.G_mul (σ k) (σ k') (σ k'') z0 (hσ k hz) (hσ k' hz') (hσ k'' hz'')
    have g1 := D.G_ne_zero (σ k) (σ k') z0 (hσ k hz) (hσ k' hz')
    have g2 := D.G_ne_zero (σ k') (σ k'') z0 (hσ k' hz') (hσ k'' hz'')
    have a1 := hh0 k z0
    have a2 := hh0 k' z0
    rw [← e]
    field_simp
  obtain ⟨β, hβ⟩ := hcoc.exists_eq_inv_mul
  -- the corrected local solutions agree up to the transition functions
  set s : (J → ℤ) → V → ℂ := fun k z => ((β k)⁻¹ : Circle) * h k z with hs
  have hss : ∀ k k', ∀ z ∈ gridBox b M k, z ∈ gridBox b M k' →
      s k' z = D.G (σ k) (σ k') z * s k z := by
    intro k k' z hz hz'
    have hk : Adj k k' := adj_of_mem_gridBox hz hz'
    have e := hγ k k' hk z ⟨hz, hz'⟩
    rw [hβ k k' hk, Circle.coe_mul, Circle.coe_inv, hr] at e
    dsimp only at e
    have hG := D.G_ne_zero (σ k) (σ k') z (hσ k hz) (hσ k' hz')
    have b1 := Circle.coe_ne_zero (β k)
    have b2 := Circle.coe_ne_zero (β k')
    have a1 := hh0 k z
    rw [eq_div_iff (mul_ne_zero hG a1)] at e
    rw [hs]
    dsimp only
    rw [Circle.coe_inv, Circle.coe_inv, ← e]
    field_simp
  -- the global solutions
  set kr : V → J → ℤ := fun z j => round ((M : ℝ) * b.repr z j) with hkr
  have hkr_mem : ∀ z, z ∈ gridBox b M (kr z) := fun z => mem_gridBox_round b M z
  set c : ι → V → ℂ := fun i z => D.G (σ (kr z)) i z * s (kr z) z with hc
  have hc_eq : ∀ i k, ∀ z ∈ gridBox b M k, z ∈ D.W i → c i z = D.G (σ k) i z * s k z := by
    intro i k z hz hi
    rw [hc]
    dsimp only
    rw [hss k (kr z) z hz (hkr_mem z), ← D.G_mul (σ k) (σ (kr z)) i z (hσ k hz)
      (hσ _ (hkr_mem z)) hi]
    ring
  have hs0 : ∀ k z, s k z ≠ 0 := fun k z => mul_ne_zero (Circle.coe_ne_zero _) (hh0 k z)
  have hsd : ∀ k, DifferentiableOn ℂ (s k) (gridBox b M k) := fun k => (hhd k).const_mul _
  refine ⟨c, fun i z hz => ?_, fun i z hz => ?_, fun i j z hi hj => ?_, fun i z hz => ?_⟩
  · set k := kr z
    have hz0 : z ∈ gridBox b M k := hkr_mem z
    have hBn : gridBox b M k ∈ 𝓝 z := (isOpen_gridBox b M k).mem_nhds hz0
    have hWn : D.W i ∈ 𝓝 z := (D.isOpen_W i).mem_nhds hz
    have hd : DifferentiableAt ℂ (fun w => D.G (σ k) i w * s k w) z :=
      ((D.differentiableOn_G (σ k) i).differentiableAt
        (inter_mem ((D.isOpen_W _).mem_nhds (hσ k hz0)) hWn)).mul
        ((hsd k).differentiableAt hBn)
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hBn, hWn] with w hw hwi
    exact hc_eq i k w hw hwi
  · rw [hc_eq i (kr z) z (hkr_mem z) hz]
    exact mul_ne_zero (D.G_ne_zero _ _ z (hσ _ (hkr_mem z)) hz) (hs0 _ z)
  · have hz0 := hkr_mem z
    rw [hc_eq j (kr z) z hz0 hj, hc_eq i (kr z) z hz0 hi,
      ← D.G_mul (σ (kr z)) i j z (hσ _ hz0) hi hj]
    ring
  · have hz0 := hkr_mem z
    rw [hc_eq i (kr z) z hz0 hz, hs]
    dsimp only
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, mul_pow, hhn _ z hz0,
      hpG (σ (kr z)) i z (hσ _ hz0) hz, Real.exp_add,
      Real.exp_log (hGpos _ _ z (hσ _ hz0) hz)]
    ring

end PeriodicCocycle

end Langlands.Analysis.SeveralComplex
