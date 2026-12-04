import Langlands.AbelianScheme.ComplexFamilyComparison
import Langlands.AlgebraicGeometry.PointTopology.SchemeHausdorffProofs

/-! # Lattice sections of the fibre exponentials -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
open Set Filter Topology Metric Matrix
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.ComplexFamily

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
open Langlands.Analysis.AdaptedChart Langlands.Analysis.LocalGroupLaw

attribute [local instance] rationalSchemeTopology

variable {S : Over ComplexBase} {A : AbelianScheme S.left}

/-- The complex points of the total space of an abelian scheme over a separated base form a
Hausdorff space. -/
theorem t2Space_total [IsSeparated S.hom] :
    T2Space (RationalPoint ℂ (complexAbelianTotal A)) := by
  have : IsSeparated (complexAbelianTotal A).hom := by
    change IsSeparated (A.X.hom ≫ S.hom); infer_instance
  let := schemePointTopology ℂ (complexAbelianTotal A) ℂ
  have := t2Space_schemePointTopology ℂ ℂ (complexAbelianTotal A)
  exact (rationalSchemePointHomeomorph ℂ (complexAbelianTotal A)).isEmbedding.t2Space

/-- A real multiple of a vector of a complex vector space by an integer is the integer
multiple. -/
theorem smul_intCast {E : Type*} [AddCommGroup E] [Module ℂ E] (n : ℤ) (v : E) :
    (((n : ℝ) : ℂ)) • v = n • v := by
  rw [Complex.ofReal_intCast, Int.cast_smul_eq_zsmul]

variable {p : RationalPoint ℂ S} {D : ChartData A p}

namespace ChartData.Window

variable (W : D.Window)

/-! ## The exponential in the total space -/

/-- The point of the total space given by the fibre exponential over `q` at `v`. -/
def expTot (q : RationalPoint ℂ S) (v : D.K) : RationalPoint ℂ (complexAbelianTotal A) :=
  complexAbelianFiberPoint A q (W.exp q v)

theorem expTot_proj (q : RationalPoint ℂ S) (v : D.K) : W.expTot q v ≫ proj A = q :=
  fiberPoint_proj A q _

theorem exp_eq_zero_iff (q : RationalPoint ℂ S) (v : D.K) :
    W.exp q v = 0 ↔ W.expTot q v = q ≫ zeroSec A := by
  rw [expTot, ← fiberPoint_zero]
  exact (fiberPoint_injective A q).eq_iff.symm

theorem continuousAt_expTot_comp {X : Type*} [TopologicalSpace X] {g : X → RationalPoint ℂ S}
    {v : X → D.K} {x₀ : X} (hx₀ : g x₀ ∈ W.qball) (hg : ContinuousAt g x₀)
    (hv : ContinuousAt v x₀) : ContinuousAt (fun x => W.expTot (g x) (v x)) x₀ :=
  ContinuousAt.comp (g := fun y : RationalPoint ℂ S × D.K => W.expTot y.1 y.2)
    (f := fun x => (g x, v x)) (W.continuousAt_exp hx₀ (v x₀)) (hg.prodMk hv)

theorem exp_sub {q : RationalPoint ℂ S} (hq : q ∈ W.qball) (v w : D.K) :
    W.exp q (v - w) = W.exp q v - W.exp q w := by
  rw [← W.expHom_apply hq, map_sub, W.expHom_apply, W.expHom_apply]

theorem exp_zsmul {q : RationalPoint ℂ S} (hq : q ∈ W.qball) (n : ℤ) (v : D.K) :
    W.exp q (n • v) = n • W.exp q v := by
  rw [← W.expHom_apply hq, map_zsmul, W.expHom_apply]

theorem exp_sum {q : RationalPoint ℂ S} (hq : q ∈ W.qball) {α : Type*} (s : Finset α)
    (f : α → D.K) : W.exp q (∑ i ∈ s, f i) = ∑ i ∈ s, W.exp q (f i) := by
  rw [← W.expHom_apply hq, map_sum]
  rfl

theorem exp_sum_zsmul {q : RationalPoint ℂ S} (hq : q ∈ W.qball) {r : ℕ} (n : Fin r → ℤ)
    {v : Fin r → D.K} (hv : ∀ j, W.exp q (v j) = 0) : W.exp q (∑ j, n j • v j) = 0 := by
  rw [W.exp_sum hq]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [W.exp_zsmul hq, hv j, smul_zero]

/-- The kernel of the fibre exponential is discrete. -/
theorem isDiscrete_ker {q : RationalPoint ℂ S} (hq : q ∈ W.qball) :
    IsDiscrete {k : D.K | W.exp q k = 0} := by
  have hr := W.uniform.r_pos
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro y hy
  have hy' : W.exp q y = 0 := hy
  refine ⟨ball y (W.r / 16), isOpen_ball, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_ball, Set.mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hz, hzk⟩
    have h1 : W.exp q (z - y) = 0 := by rw [W.exp_sub hq, hzk, hy', sub_zero]
    have h2 : ‖z - y‖ ≤ W.r / 16 := by rw [← dist_eq_norm]; exact hz.le
    exact sub_eq_zero.1 (W.exp_eq_zero_of_small hq h2 h1)
  · rintro rfl
    exact ⟨mem_ball_self (by positivity), hy'⟩

/-! ## Lattice sections -/

/-- The lattice section through `c`: the vector `c` corrected by the logarithm of its
exponential over `q`. -/
def lam (c : D.K) (q : RationalPoint ℂ S) : D.K := c - W.lg (W.expTot q c)

/-- The base points over which the lattice section through `c` is a period. -/
def lamDom (c : D.K) : Set (RationalPoint ℂ S) := {q | q ∈ W.qball ∧ W.expTot q c ∈ W.tball}

theorem continuousAt_expTot_const {q : RationalPoint ℂ S} (hq : q ∈ W.qball) (c : D.K) :
    ContinuousAt (fun q' => W.expTot q' c) q :=
  W.continuousAt_expTot_comp (g := fun q' => q') (v := fun _ => c) hq continuousAt_id
    continuousAt_const

theorem isOpen_lamDom (c : D.K) : IsOpen (W.lamDom c) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  filter_upwards [W.isOpen_qball.mem_nhds hq.1,
    (W.continuousAt_expTot_const hq.1 c).preimage_mem_nhds (W.isOpen_tball.mem_nhds hq.2)]
    with q' h2 h3
  exact ⟨h2, h3⟩

theorem exp_lam {c : D.K} {q : RationalPoint ℂ S} (hq : q ∈ W.lamDom c) :
    W.exp q (W.lam c q) = 0 := by
  have h := (W.exp_lg hq.1 hq.2 (W.expTot_proj q c)).2
  rw [lam, W.exp_sub hq.1, h, expTot, toFiber_fiberPoint, sub_self]

theorem continuousAt_lam {c : D.K} {q : RationalPoint ℂ S} (hq : q ∈ W.lamDom c) :
    ContinuousAt (W.lam c) q := by
  have h2 : ContinuousAt W.lg (W.expTot q c) :=
    W.continuousOn_lg.continuousAt (W.isOpen_tball.mem_nhds hq.2)
  exact continuousAt_const.sub (ContinuousAt.comp (g := W.lg) (f := fun q' => W.expTot q' c)
    h2 (W.continuousAt_expTot_const hq.1 c))

theorem mem_lamDom_self {c : D.K} (hc : W.exp p c = 0) : p ∈ W.lamDom c := by
  refine ⟨W.mem_qball, ?_⟩
  rw [expTot, hc, fiberPoint_zero]
  exact W.zeroSec_mem_tball W.mem_qball

theorem lam_self {c : D.K} (hc : W.exp p c = 0) : W.lam c p = c := by
  rw [lam, expTot, hc, fiberPoint_zero, W.lg_zeroSec W.mem_qball, sub_zero]

/-! ## Real frames at the centre -/

/-- Real coordinates on the fibre direction attached to an integral basis `c` of the kernel of
the fibre exponential over the centre `p`. -/
structure Frame (r : ℕ) where
  /-- The integral basis of the kernel over the centre. -/
  c : Fin r → D.K
  /-- The real coordinates. -/
  κ : D.K →+ (Fin r → ℝ)
  continuous_κ : Continuous κ
  κ_smul : ∀ (t : ℝ) (k : D.K), κ ((t : ℂ) • k) = t • κ k
  κ_injective : Function.Injective κ
  κ_c : ∀ j, κ (c j) = Pi.single j 1
  exp_c : ∀ j, W.exp p (c j) = 0
  span_c : ∀ k, W.exp p k = 0 → ∃ n : Fin r → ℤ, k = ∑ j, n j • c j

namespace Frame

variable {W} {r : ℕ} (F : W.Frame r)

/-- The lattice sections through the frame vectors. -/
def sec (j : Fin r) (q : RationalPoint ℂ S) : D.K := W.lam (F.c j) q

/-- The real coordinate matrix of a family of vectors. -/
def matOf (v : Fin r → D.K) : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => F.κ (v j) i

/-- The real coordinate matrix of the lattice sections. -/
def mat (q : RationalPoint ℂ S) : Matrix (Fin r) (Fin r) ℝ := F.matOf fun j => F.sec j q

/-- The base points over which all lattice sections are periods. -/
def dom : Set (RationalPoint ℂ S) := W.qball ∩ ⋂ j, W.lamDom (F.c j)

/-- The base points over which the lattice sections are moreover real-linearly independent. -/
def good : Set (RationalPoint ℂ S) := {q | q ∈ F.dom ∧ (F.mat q).det ≠ 0}

theorem isOpen_dom : IsOpen F.dom :=
  W.isOpen_qball.inter (isOpen_iInter_of_finite fun _ => W.isOpen_lamDom _)

theorem mem_dom_self : p ∈ F.dom :=
  ⟨W.mem_qball, mem_iInter.2 fun j => W.mem_lamDom_self (F.exp_c j)⟩

theorem exp_sec {q : RationalPoint ℂ S} (hq : q ∈ F.dom) (j : Fin r) :
    W.exp q (F.sec j q) = 0 :=
  W.exp_lam (mem_iInter.1 hq.2 j)

theorem continuousAt_sec {q : RationalPoint ℂ S} (hq : q ∈ F.dom) (j : Fin r) :
    ContinuousAt (F.sec j) q :=
  W.continuousAt_lam (mem_iInter.1 hq.2 j)

theorem sec_self (j : Fin r) : F.sec j p = F.c j := W.lam_self (F.exp_c j)

theorem kappa_sum (t : Fin r → ℝ) (v : Fin r → D.K) :
    F.κ (∑ j, (t j : ℂ) • v j) = F.matOf v *ᵥ t := by
  rw [map_sum]
  ext i
  simp only [F.κ_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    matOf, Matrix.of_apply, mul_comm]

theorem matOf_c : F.matOf F.c = 1 := by
  ext i j
  simp only [matOf, Matrix.of_apply, F.κ_c, Pi.single_apply, Matrix.one_apply]

theorem kappa_sum_c (t : Fin r → ℝ) : F.κ (∑ j, (t j : ℂ) • F.c j) = t := by
  rw [F.kappa_sum, F.matOf_c, Matrix.one_mulVec]

theorem mat_self : F.mat p = 1 := by
  rw [mat]
  simp only [F.sec_self]
  exact F.matOf_c

theorem continuousAt_mat {q : RationalPoint ℂ S} (hq : q ∈ F.dom) : ContinuousAt F.mat q := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  exact ContinuousAt.comp (g := fun k : D.K => F.κ k i) (f := F.sec j)
    ((continuous_apply i).comp F.continuous_κ).continuousAt (F.continuousAt_sec hq j)

theorem isOpen_good : IsOpen F.good := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hdet : ContinuousAt (fun q' => (F.mat q').det) q :=
    ContinuousAt.comp (g := fun M : Matrix (Fin r) (Fin r) ℝ => M.det) (f := F.mat)
      (continuous_id.matrix_det.continuousAt) (F.continuousAt_mat hq.1)
  filter_upwards [F.isOpen_dom.mem_nhds hq.1, hdet.eventually_ne hq.2] with q' h1 h2
  exact ⟨h1, h2⟩

theorem mem_good_self : p ∈ F.good :=
  ⟨F.mem_dom_self, by rw [F.mat_self, Matrix.det_one]; exact one_ne_zero⟩

theorem independent {q : RationalPoint ℂ S} (hq : q ∈ F.good) (t : Fin r → ℝ)
    (h : ∑ j, (t j : ℂ) • F.sec j q = 0) : t = 0 := by
  have h1 := F.kappa_sum t fun j => F.sec j q
  rw [h, map_zero] at h1
  exact Matrix.eq_zero_of_mulVec_eq_zero hq.2 h1.symm

theorem int_independent {q : RationalPoint ℂ S} (hq : q ∈ F.good) (n : Fin r → ℤ)
    (h : ∑ j, n j • F.sec j q = 0) : n = 0 := by
  have h1 := F.independent hq (fun j => (n j : ℝ)) (by simpa only [smul_intCast] using h)
  funext j
  have h2 := congrFun h1 j
  simp only [Pi.zero_apply, Int.cast_eq_zero] at h2
  exact h2

theorem exists_real_coords {q : RationalPoint ℂ S} (hq : q ∈ F.good) (k : D.K) :
    ∃ t : Fin r → ℝ, k = ∑ j, (t j : ℂ) • F.sec j q := by
  refine ⟨(F.mat q)⁻¹ *ᵥ F.κ k, F.κ_injective ?_⟩
  rw [F.kappa_sum]
  change F.κ k = F.mat q *ᵥ ((F.mat q)⁻¹ *ᵥ F.κ k)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hq.2),
    Matrix.one_mulVec]

theorem continuousAt_lincomb {X : Type*} [TopologicalSpace X] {x₀ : X} {t : X → Fin r → ℝ}
    {g : X → RationalPoint ℂ S} (ht : ContinuousAt t x₀) (hg : ContinuousAt g x₀)
    (hx₀ : g x₀ ∈ F.dom) : ContinuousAt (fun x => ∑ j, (t x j : ℂ) • F.sec j (g x)) x₀ := by
  refine tendsto_finsetSum Finset.univ fun j _ => ?_
  have h1 : ContinuousAt (fun x => ((t x j : ℝ) : ℂ)) x₀ :=
    ContinuousAt.comp (g := fun u : Fin r → ℝ => ((u j : ℝ) : ℂ)) (f := t)
      (Complex.continuous_ofReal.comp (continuous_apply j)).continuousAt ht
  have h2 : ContinuousAt (fun x => F.sec j (g x)) x₀ :=
    ContinuousAt.comp (g := F.sec j) (f := g) (F.continuousAt_sec hx₀ j) hg
  exact h1.smul h2

/-! ## Generation of the lattices near the centre -/

theorem eventually_int [IsSeparated S.hom] (s : Fin r → ℝ) :
    ∀ᶠ x : RationalPoint ℂ S × (Fin r → ℝ) in 𝓝 (p, s), x.1 ∈ F.good →
      W.exp x.1 (∑ j, (x.2 j : ℂ) • F.sec j x.1) = 0 →
        ∃ n : Fin r → ℤ, x.2 = fun j => (n j : ℝ) := by
  have hr := W.uniform.r_pos
  have hsum : ContinuousAt (fun x : RationalPoint ℂ S × (Fin r → ℝ) =>
      ∑ j, (x.2 j : ℂ) • F.sec j x.1) (p, s) :=
    F.continuousAt_lincomb continuousAt_snd continuousAt_fst F.mem_dom_self
  by_cases h : W.exp p (∑ j, (s j : ℂ) • F.c j) = 0
  · obtain ⟨n, hn⟩ := F.span_c _ h
    have hs : s = fun j => (n j : ℝ) := by
      have h1 := F.kappa_sum_c s
      rw [hn] at h1
      simp_rw [← smul_intCast] at h1
      rw [F.kappa_sum_c] at h1
      exact h1.symm
    have hd : ContinuousAt (fun x : RationalPoint ℂ S × (Fin r → ℝ) =>
        ∑ j, ((x.2 - s) j : ℂ) • F.sec j x.1) (p, s) :=
      F.continuousAt_lincomb (continuousAt_snd.sub continuousAt_const) continuousAt_fst
        F.mem_dom_self
    have hd0 : (∑ j, (((p, s).2 - s) j : ℂ) • F.sec j (p, s).1) = 0 := by
      simp only [sub_self, Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]
    have hball := hd.preimage_mem_nhds (ball_mem_nhds _ (show (0 : ℝ) < W.r / 16 by positivity))
    rw [hd0] at hball
    filter_upwards [hball] with x hx hgood hexp
    rw [mem_preimage, mem_ball_zero_iff] at hx
    have hq := hgood.1.1
    have hzs : W.exp x.1 (∑ j, (s j : ℂ) • F.sec j x.1) = 0 := by
      rw [hs]
      simp_rw [smul_intCast]
      exact W.exp_sum_zsmul hq n (F.exp_sec hgood.1)
    have hsplit : (∑ j, ((x.2 - s) j : ℂ) • F.sec j x.1) =
        (∑ j, (x.2 j : ℂ) • F.sec j x.1) - ∑ j, (s j : ℂ) • F.sec j x.1 := by
      simp only [Pi.sub_apply, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
    have hexp' : W.exp x.1 (∑ j, ((x.2 - s) j : ℂ) • F.sec j x.1) = 0 := by
      rw [hsplit, W.exp_sub hq, hexp, hzs, sub_zero]
    have hzero := W.exp_eq_zero_of_small hq hx.le hexp'
    have ht := F.independent hgood (x.2 - s) hzero
    refine ⟨n, ?_⟩
    rw [← hs]
    exact sub_eq_zero.1 ht
  · have := t2Space_total (A := A)
    have hZ : ContinuousAt (fun x : RationalPoint ℂ S × (Fin r → ℝ) =>
        W.expTot x.1 (∑ j, (x.2 j : ℂ) • F.sec j x.1)) (p, s) :=
      W.continuousAt_expTot_comp (g := Prod.fst) W.mem_qball continuousAt_fst hsum
    have hY : ContinuousAt (fun x : RationalPoint ℂ S × (Fin r → ℝ) => x.1 ≫ zeroSec A) (p, s) :=
      ((continuous_rationalSchemePointMap ℂ (zeroSec A)).comp continuous_fst).continuousAt
    have hne : W.expTot (p, s).1 (∑ j, ((p, s).2 j : ℂ) • F.sec j (p, s).1) ≠
        (p, s).1 ≫ zeroSec A := by
      change W.expTot p (∑ j, (s j : ℂ) • F.sec j p) ≠ p ≫ zeroSec A
      simp only [F.sec_self]
      rwa [Ne, ← W.exp_eq_zero_iff]
    filter_upwards [(hZ.ne_iff_eventually_ne hY).1 hne] with x hx hgood hexp
    exact absurd ((W.exp_eq_zero_iff _ _).1 hexp) hx

theorem eventually_forall_int [IsSeparated S.hom] :
    ∀ᶠ q in 𝓝 p, ∀ s ∈ Icc (0 : Fin r → ℝ) 1, q ∈ F.good →
      W.exp q (∑ j, (s j : ℂ) • F.sec j q) = 0 → ∃ n : Fin r → ℤ, s = fun j => (n j : ℝ) :=
  isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => F.eventually_int s

theorem span_sec {q : RationalPoint ℂ S} (hq : q ∈ F.good)
    (hint : ∀ s ∈ Icc (0 : Fin r → ℝ) 1, q ∈ F.good →
      W.exp q (∑ j, (s j : ℂ) • F.sec j q) = 0 → ∃ n : Fin r → ℤ, s = fun j => (n j : ℝ))
    (k : D.K) (hk : W.exp q k = 0) : ∃ n : Fin r → ℤ, k = ∑ j, n j • F.sec j q := by
  obtain ⟨t, ht⟩ := F.exists_real_coords hq k
  have hqb := hq.1.1
  let m : Fin r → ℤ := fun j => ⌊t j⌋
  let s : Fin r → ℝ := fun j => Int.fract (t j)
  have hsI : s ∈ Icc (0 : Fin r → ℝ) 1 :=
    ⟨fun j => Int.fract_nonneg _, fun j => (Int.fract_lt_one _).le⟩
  have e1 : ∀ j, ((t j : ℝ) : ℂ) • F.sec j q = m j • F.sec j q + ((s j : ℝ) : ℂ) • F.sec j q :=
    fun j => by rw [← smul_intCast, ← add_smul, ← Complex.ofReal_add, Int.floor_add_fract]
  have hk' : k = ∑ j, m j • F.sec j q + ∑ j, ((s j : ℝ) : ℂ) • F.sec j q := by
    rw [ht, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => e1 j
  have hexp : W.exp q (∑ j, ((s j : ℝ) : ℂ) • F.sec j q) = 0 := by
    have : (∑ j, ((s j : ℝ) : ℂ) • F.sec j q) = k - ∑ j, m j • F.sec j q := by
      rw [hk']; abel
    rw [this, W.exp_sub hqb, hk, W.exp_sum_zsmul hqb m (F.exp_sec hq.1), sub_zero]
  obtain ⟨n, hn⟩ := hint s hsI hq hexp
  refine ⟨m + n, ?_⟩
  rw [hk', hn]
  simp_rw [smul_intCast, Pi.add_apply, add_smul, Finset.sum_add_distrib]

end Frame

end ChartData.Window

end Langlands.AbelianScheme.ComplexFamily
