import Langlands.Analysis.HolomorphicInwardAverage
import Langlands.Representation.RealReductive.ChamberFaceInwardDirection
import Langlands.Representation.RealReductive.ChamberFaceTransport

/-! # Holomorphic extension on a tube over a chamber face -/

noncomputable section

set_option autoImplicit false

open Filter Metric Set
open scoped BigOperators Topology

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Analysis

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {C : Type w} [Fintype C]

local notation "Δ" => P.simpleRestrictedRoots
local notation "Axes" => C ⊕ Δ

/-- Inward motion in the complementary root coordinates leaves the central and
active coordinates fixed. -/
def chamberFaceInwardDirection (S : Set Δ) : Axes → ℂ :=
  Sum.elim (fun _ => 0) (P.chamberFaceInwardRootDirection S)

theorem norm_chamberFaceInwardDirection_le_one (S : Set Δ) :
    ‖P.chamberFaceInwardDirection (C := C) S‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (Sum.rec (fun _ => by simp
    [chamberFaceInwardDirection]) fun j => ?_)
  exact (norm_le_pi_norm (P.chamberFaceInwardRootDirection S) j).trans
    (P.norm_chamberFaceInwardRootDirection_le_one S)

/-- The tube of deep active points over a neighborhood of the complementary
coordinates of `a`, including points on a complementary root hyperplane. -/
def chamberFaceGermTube (S : Set Δ) (a : Axes → ℝ) (δ : ℝ) : Set (Axes → ℂ) :=
  (fun z j => z (Sum.inr j)) ⁻¹' P.chamberFaceTube S ∩
    P.chamberFaceTransportBase S a ⁻¹' ball (realCoordinateInclusion a) δ

theorem isOpen_chamberFaceGermTube (S : Set Δ) (a : Axes → ℝ) (δ : ℝ) :
    IsOpen (P.chamberFaceGermTube S a δ) :=
  ((P.isOpen_chamberFaceTube S).preimage
    (continuous_pi fun j => continuous_apply (Sum.inr j))).inter
      (isOpen_ball.preimage (P.differentiable_chamberFaceTransportBase S a).continuous)

omit [Fintype C] in
private theorem chamberFaceTransportBase_eq_of_compl {S : Set Δ} (a : Axes → ℝ)
    {z w : Axes → ℂ} (h : ∀ j ∉ S, z (Sum.inr j) = w (Sum.inr j)) :
    P.chamberFaceTransportBase S a z = P.chamberFaceTransportBase S a w := by
  ext i
  cases i with
  | inl i => simp
  | inr j =>
    by_cases hj : j ∈ S
    · simp [P.chamberFaceTransportBase_apply_active a _ hj]
    · simpa only [P.chamberFaceTransportBase_apply_compl a _ hj] using h j hj

omit [Fintype C] in
@[simp]
theorem chamberFaceTransportBase_self (S : Set Δ) (a : Axes → ℝ) :
    P.chamberFaceTransportBase S a (realCoordinateInclusion a) = realCoordinateInclusion a := by
  ext i
  cases i with
  | inl i => simp
  | inr j =>
    by_cases hj : j ∈ S
    · simp [P.chamberFaceTransportBase_apply_active a _ hj]
    · exact P.chamberFaceTransportBase_apply_compl a _ hj

private theorem dist_chamberFaceTransportBase_le (S : Set Δ) (a : Axes → ℝ)
    (z w : Axes → ℂ) :
    dist (P.chamberFaceTransportBase S a z) (P.chamberFaceTransportBase S a w) ≤ dist z w := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  cases i with
  | inl i => simp
  | inr j =>
    by_cases hj : j ∈ S
    · simp [P.chamberFaceTransportBase_apply_active a _ hj]
    · simpa only [P.chamberFaceTransportBase_apply_compl a _ hj] using
        dist_le_pi_dist z w (Sum.inr j)

theorem convex_chamberFaceGermTube (S : Set Δ) (a : Axes → ℝ) (δ : ℝ) :
    Convex ℝ (P.chamberFaceGermTube S a δ) := by
  classical
  let L := P.chamberFaceComplementProjection (C := C) S
  let ac := realCoordinateInclusion a
  let base : (Axes → ℂ) →ᵃ[ℝ] (Axes → ℂ) :=
    (L.restrictScalars ℝ).toLinearMap.toAffineMap + AffineMap.const ℝ _ (ac - L ac)
  refine Convex.inter ?_ ((convex_ball ac δ).affine_preimage base)
  let reCoords : (Axes → ℂ) →ₗ[ℝ] (Δ → ℝ) :=
    LinearMap.pi fun j => Complex.reCLM.toLinearMap.comp (LinearMap.proj (Sum.inr j))
  have hconv : Convex ℝ (pi univ fun j : Δ =>
      Iio (if j ∈ S then -P.chamberFaceDepth else 1)) := by
    exact convex_pi fun _ _ => convex_Iio _
  convert hconv.linear_preimage reCoords using 1
  ext z
  simp only [mem_preimage, chamberFaceTube, mem_ofPred_eq, Set.mem_pi, mem_univ,
    true_implies, mem_Iio]
  change ((∀ j ∈ S, (z (Sum.inr j)).re < -P.chamberFaceDepth) ∧
      (∀ j ∉ S, (z (Sum.inr j)).re < 1)) ↔
    ∀ j : Δ, (z (Sum.inr j)).re < if j ∈ S then -P.chamberFaceDepth else 1
  constructor
  · intro h j
    by_cases hj : j ∈ S
    · simpa only [ite_eq_left hj] using h.1 j hj
    · simpa only [ite_eq_right hj] using h.2 j hj
  · exact fun h => ⟨fun j hj => by simpa only [ite_eq_left hj] using h j,
      fun j hj => by simpa only [ite_eq_right hj] using h j⟩

private theorem dist_add_smul_chamberFaceInwardDirection_le (S : Set Δ)
    (z : Axes → ℂ) (t : ℂ) :
    dist (z + t • P.chamberFaceInwardDirection S) z ≤ ‖t‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg t) (P.norm_chamberFaceInwardDirection_le_one S)

omit [Fintype C] in
private theorem shiftedReal_mem_chamberFaceTube {S : Set Δ} {a : Axes → ℝ}
    (ha : ∀ j ∈ S, a (Sum.inr j) < -P.chamberFaceDepth)
    (hn : ∀ j ∉ S, a (Sum.inr j) ≤ 0) {t : ℂ} (ht : ‖t‖ < 1) :
    (fun j => (a (Sum.inr j) : ℂ) + t * P.chamberFaceInwardRootDirection S j) ∈
      P.chamberFaceTube S := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · simpa [hj] using ha j hj
  · have hre := Complex.abs_re_le_norm t
    have hneg := neg_le_abs t.re
    simp only [P.chamberFaceInwardRootDirection_apply_compl hj, mul_neg_one,
      Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    linarith [hn j hj]

private theorem exists_inwardCircle_chamberFaceGermTube
    {S : Set Δ} {a : Axes → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ j ∈ S, a (Sum.inr j) < -P.chamberFaceDepth)
    (hn : ∀ j ∉ S, a (Sum.inr j) ≤ 0) :
    ∃ δ > 0, ∃ ρ > 0, ρ < r / 4 ∧ ρ < 1 / 4 ∧
      2 * P.chamberFaceDepth * (2 * ρ) < Real.pi ∧
      P.chamberFaceGermTube S a δ ⊆
        affineCircleDomain (P.chamberFaceTransportDomain S a r)
          (P.chamberFaceInwardDirection S) ρ := by
  let ac := realCoordinateInclusion a
  let d := P.chamberFaceInwardDirection (C := C) S
  let U := P.chamberFaceTransportDomain S a r
  have hreg := P.eventually_radialRootDenominators_exp_ne_zero_inward_punctured
    (S := S) (fun j => a (Sum.inr j))
  obtain ⟨η, hη, hregular⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp hreg)
  let D := P.chamberFaceDepth
  have hD : 0 < D := P.chamberFaceDepth_pos
  let m := min η (min (r / 4) (min (1 / 4) (Real.pi / (4 * D))))
  have hm : 0 < m := lt_min hη (lt_min (by positivity)
    (lt_min (by norm_num) (by positivity)))
  let ρ := m / 2
  have hρ : 0 < ρ := half_pos hm
  have hρm : ρ < m := half_lt_self hm
  have hρη : ρ < η := hρm.trans_le (min_le_left _ _)
  have hρr : ρ < r / 4 := hρm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρ1 : ρ < 1 / 4 := hρm.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρD : 2 * D * (2 * ρ) < Real.pi := by
    have h := hρm.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h' := (lt_div_iff₀ (show 0 < 4 * D by positivity)).mp h
    linarith
  have hbaseBall {z : Axes → ℂ} (hz : z ∈ ball ac r) :
      P.chamberFaceTransportBase S a z ∈ ball ac r := by
    exact (by simpa only [ac, P.chamberFaceTransportBase_self] using
      P.dist_chamberFaceTransportBase_le S a z ac :
        dist (P.chamberFaceTransportBase S a z) ac ≤ dist z ac).trans_lt hz
  have hac : ac ∈ affineCircleDomain U d ρ := by
    intro t ht
    have htnorm : ‖t‖ = ρ := by simpa only [mem_sphere, dist_zero_right] using ht
    have htne : t ≠ 0 := by
      intro hz
      exact hρ.ne (by simpa only [hz, norm_zero] using htnorm)
    have htreg := hregular (y := t) (by simpa [mem_ball, dist_zero_right, htnorm] using hρη)
      (show t ∈ ({0}ᶜ : Set ℂ) from htne)
    refine ⟨P.mem_chamberFaceRegularDomain_iff.mpr ⟨?_, ?_⟩, hbaseBall ?_⟩
    · exact P.shiftedReal_mem_chamberFaceTube ha hn (htnorm ▸ hρ1.trans (by norm_num))
    · simpa only [ac, d, realCoordinateInclusion_apply, Pi.add_apply, Pi.smul_apply,
        chamberFaceInwardDirection, Sum.elim_inr] using htreg
    · exact (P.dist_add_smul_chamberFaceInwardDirection_le S ac t).trans_lt
        (htnorm ▸ hρr.trans (by linarith))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp
    (isOpen_affineCircleDomain (P.isOpen_chamberFaceTransportDomain S a r) d ρ) ac hac
  refine ⟨δ, hδ, ρ, hρ, hρr, hρ1, hρD, fun z hz t ht => ?_⟩
  let b := P.chamberFaceTransportBase S a z
  have hb : b + t • d ∈ U := hδsub hz.2 t ht
  have hcompl (j : Δ) (hj : j ∉ S) : (b + t • d) (Sum.inr j) = (z + t • d) (Sum.inr j) := by
    simp only [b, Pi.add_apply, P.chamberFaceTransportBase_apply_compl a z hj]
  have htube : (fun j => (z + t • d) (Sum.inr j)) ∈ P.chamberFaceTube S := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · simpa [d, chamberFaceInwardDirection, hj] using hz.1.1 j hj
    · change ((z + t • d) (Sum.inr j)).re < 1
      rw [← hcompl j hj]
      exact hb.1.1.2 j hj
  refine ⟨P.mem_chamberFaceRegularDomain_of_eq_on_compl hb.1 htube hcompl, ?_⟩
  change P.chamberFaceTransportBase S a (z + t • d) ∈ ball ac r
  rw [← P.chamberFaceTransportBase_eq_of_compl a hcompl]
  exact hb.2

variable {E : Type (max u w)} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- Averaging regular transport along a fixed inward circle extends the real
solution to a tube that includes the complementary walls. The same average
agrees with the real solution throughout the real part of this tube. -/
theorem exists_affineCircleAverage_on_chamberFaceGermTube
    {S : Set Δ} {a : Axes → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ j ∈ S, a (Sum.inr j) < -P.chamberFaceDepth)
    (hn : ∀ j ∉ S, a (Sum.inr j) ≤ 0)
    {f : (Axes → ℝ) → E} (hf : ∀ x, AnalyticAt ℝ f x)
    {g T : (Axes → ℂ) → E}
    (hg : DifferentiableOn ℂ g (ball (realCoordinateInclusion a) r))
    (hgf : ∀ x : Axes → ℝ, realCoordinateInclusion x ∈
      ball (realCoordinateInclusion a) r → g (realCoordinateInclusion x) = f x)
    (hT : DifferentiableOn ℂ T (P.chamberFaceTransportDomain S a r))
    (hTf : ∀ x : Axes → ℝ, realCoordinateInclusion x ∈ P.chamberFaceTransportDomain S a r →
      (∀ j : Δ, x (Sum.inr j) < 0) → T (realCoordinateInclusion x) = f x) :
    ∃ δ > 0, ∃ ρ > 0,
      P.chamberFaceGermTube S a δ ⊆ affineCircleDomain (P.chamberFaceTransportDomain S a r)
        (P.chamberFaceInwardDirection S) ρ ∧
      DifferentiableOn ℂ (affineCircleAverage T (P.chamberFaceInwardDirection S) ρ)
        (P.chamberFaceGermTube S a δ) ∧
      ∀ x : Axes → ℝ, realCoordinateInclusion x ∈ P.chamberFaceGermTube S a δ →
        affineCircleAverage T (P.chamberFaceInwardDirection S) ρ
          (realCoordinateInclusion x) = f x := by
  obtain ⟨δ, hδ, ρ, hρ, hρr, hρ1, hρD, hsub⟩ :=
    P.exists_inwardCircle_chamberFaceGermTube hr ha hn
  let ac := realCoordinateInclusion a
  let d := P.chamberFaceInwardDirection (C := C) S
  let W := P.chamberFaceGermTube S a δ
  let F := affineCircleAverage T d ρ
  have hW : IsOpen W := P.isOpen_chamberFaceGermTube S a δ
  have hF : DifferentiableOn ℂ F W :=
    (differentiableOn_affineCircleAverage (P.isOpen_chamberFaceTransportDomain S a r)
      hT d hρ).mono hsub
  refine ⟨δ, hδ, ρ, hρ, hsub, hF, ?_⟩
  have hlocal (x : Axes → ℝ) (hx : realCoordinateInclusion x ∈ W)
      (hxball : realCoordinateInclusion x ∈ ball ac (r / 4))
      (hxnonpos : ∀ j ∉ S, x (Sum.inr j) ≤ 0) : F (realCoordinateInclusion x) = f x := by
    let xc := realCoordinateInclusion x
    have hxactive : ∀ j ∈ S, x (Sum.inr j) < -P.chamberFaceDepth := fun j hj => by
      simpa only [realCoordinateInclusion_apply, Complex.ofReal_re] using hx.1.1 j hj
    have hdisc : MapsTo (fun t : ℂ => xc + t • d) (ball 0 (2 * ρ)) (ball ac r) := by
      intro t ht
      have htnorm : ‖t‖ < 2 * ρ := by simpa only [mem_ball, dist_zero_right] using ht
      calc
        dist (xc + t • d) ac ≤ dist (xc + t • d) xc + dist xc ac := dist_triangle _ _ _
        _ ≤ ‖t‖ + dist xc ac :=
          add_le_add (P.dist_add_smul_chamberFaceInwardDirection_le S xc t) le_rfl
        _ < r := by
          have : dist xc ac < r / 4 := hxball
          linarith
    have hslit : MapsTo (fun t : ℂ => xc + t • d) (rightSlitDisk (2 * ρ))
        (P.chamberFaceTransportDomain S a r) := by
      intro t ht
      have htnorm : ‖t‖ < 2 * ρ := by simpa only [mem_ball, dist_zero_right] using ht.1
      have htube := P.shiftedReal_mem_chamberFaceTube hxactive hxnonpos
        (htnorm.trans (by linarith))
      refine ⟨P.mem_chamberFaceRegularDomain_iff.mpr ⟨htube, fun α hα => ?_⟩, ?_⟩
      · have htD := (mul_lt_mul_of_pos_left htnorm
          (mul_pos (by norm_num : (0 : ℝ) < 2) P.chamberFaceDepth_pos)).trans hρD
        simpa only [xc, d, realCoordinateInclusion_apply, Pi.add_apply, Pi.smul_apply,
          chamberFaceInwardDirection, Sum.elim_inr] using
          P.radialRootDenominator_exp_ne_zero_inward α hα hxnonpos htD ht.2
      · have hdist := P.dist_chamberFaceTransportBase_le S a (xc + t • d) ac
        rw [show P.chamberFaceTransportBase S a ac = ac from P.chamberFaceTransportBase_self S a]
          at hdist
        exact hdist.trans_lt (hdisc ht.1)
    have heq (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) ρ) :
        T (xc + (s : ℂ) • d) = g (xc + (s : ℂ) • d) := by
      let y : Axes → ℝ := x + s • (fun i => (d i).re)
      have hinc : realCoordinateInclusion y = xc + (s : ℂ) • d := by
        funext i
        cases i with
        | inl i => simp [y, xc, d, chamberFaceInwardDirection]
        | inr j =>
          by_cases hj : j ∈ S <;> simp [y, xc, d, chamberFaceInwardDirection, hj]
      have hys : ∀ j : Δ, y (Sum.inr j) < 0 := by
        intro j
        by_cases hj : j ∈ S
        · simpa [y, d, chamberFaceInwardDirection, hj] using
            (hxactive j hj).trans (neg_lt_zero.mpr P.chamberFaceDepth_pos)
        · have hs' : 0 < s := hs.1
          simpa [y, d, chamberFaceInwardDirection, hj] using sub_neg_of_lt
            ((hxnonpos j hj).trans_lt hs')
      have hsball : (s : ℂ) ∈ ball 0 (2 * ρ) := by
        have hs' : s < 2 * ρ := hs.2.trans (by linarith)
        simpa [mem_ball, dist_zero_right, abs_of_pos hs.1] using hs'
      have hsslit : (s : ℂ) ∈ rightSlitDisk (2 * ρ) :=
        ⟨hsball, Or.inl (by simpa using hs.1)⟩
      rw [← hinc]
      exact (hTf y (hinc ▸ hslit hsslit) hys).trans (hgf y (hinc ▸ hdisc hsball)).symm
    exact (affineCircleAverage_eq_of_agree_positive_real hT hg hρ
      (hsub hx) hslit hdisc hρ heq).trans (hgf x (ball_subset_ball (by linarith) hxball))
  let reals : Set (Axes → ℝ) := realCoordinateInclusion ⁻¹' W
  have hreals : IsOpen reals := hW.preimage realCoordinateInclusion.continuous
  have hc : Convex ℝ reals :=
    (P.convex_chamberFaceGermTube S a δ).linear_preimage realCoordinateInclusion.toLinearMap
  have haW : a ∈ reals := by
    refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
    · simpa only [realCoordinateInclusion_apply, Complex.ofReal_re] using ha j hj
    · simpa only [realCoordinateInclusion_apply, Complex.ofReal_re] using
        (hn j hj).trans_lt zero_lt_one
    · simpa only [mem_preimage, P.chamberFaceTransportBase_self] using mem_ball_self hδ
  let V := reals ∩ realCoordinateInclusion ⁻¹' ball ac (r / 4)
  have hV : IsOpen V := hreals.inter (isOpen_ball.preimage realCoordinateInclusion.continuous)
  have haV : a ∈ V := ⟨haW, mem_ball_self (by positivity)⟩
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV a haV
  let b : Axes → ℝ := fun i => a i - ε / 2
  have hb : b ∈ V := hεV (show dist b a < ε from
    ((dist_pi_le_iff (half_pos hε).le).mpr fun i => by
      simp [b, abs_of_pos hε]).trans_lt (half_lt_self hε))
  have hbneg (j : Δ) : b (Sum.inr j) < 0 := by
    have hau : a (Sum.inr j) ≤ 0 := by
      by_cases hj : j ∈ S
      · exact ((ha j hj).trans (neg_lt_zero.mpr P.chamberFaceDepth_pos)).le
      · exact hn j hj
    exact sub_neg_of_lt (hau.trans_lt (half_pos hε))
  let strict : Set (Axes → ℝ) := {x | ∀ j : Δ, x (Sum.inr j) < 0}
  have hstrict : IsOpen strict := by
    rw [show strict = ⋂ j : Δ, {x : Axes → ℝ | x (Sum.inr j) < 0} by ext x; simp [strict]]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply _) continuous_const
  have hevent : (F ∘ (realCoordinateInclusion : (Axes → ℝ) → Axes → ℂ)) =ᶠ[𝓝 b] f := by
    filter_upwards [(hV.inter hstrict).mem_nhds ⟨hb, hbneg⟩] with x hx
    exact hlocal x hx.1.1 hx.1.2 fun j _ => (hx.2 j).le
  have hFanalytic : AnalyticOnNhd ℝ (F ∘ (realCoordinateInclusion : (Axes → ℝ) → Axes → ℂ))
      reals := fun x hx =>
    (((SeveralComplex.analyticOnNhd_of_differentiableOn hW hF) _ hx).restrictScalars
      (𝕜 := ℝ)).comp (realCoordinateInclusion.analyticAt x)
  exact hFanalytic.eqOn_of_preconnected_of_eventuallyEq (fun x _ => hf x)
    hc.isPreconnected hb.1 hevent

/-- A real analytic radial solution with a local holomorphic representative
extends to the deep active tube over a neighborhood of a real complementary
point in the closed chamber. -/
theorem exists_differentiableOn_chamberFaceGermTube
    {S : Set Δ} {a : Axes → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ j ∈ S, a (Sum.inr j) < -P.chamberFaceDepth)
    (hn : ∀ j ∉ S, a (Sum.inr j) ≤ 0)
    {A : Axes → (Δ → ℂ) → E →L[ℂ] E}
    (hA : ∀ i, DifferentiableOn ℂ (A i) P.radialRootRegularDomain)
    {f : (Axes → ℝ) → E} (hf : ∀ x, AnalyticAt ℝ f x)
    (hODE : ∀ x : Axes → ℝ, (∀ j : Δ, x (Sum.inr j) < 0) → ∀ v : Axes → ℝ,
      fderiv ℝ f x v =
        ∑ i, v i • A i (fun j => (Real.exp (x (Sum.inr j)) : ℂ)) (f x))
    {g : (Axes → ℂ) → E}
    (hg : DifferentiableOn ℂ g (ball (realCoordinateInclusion a) r))
    (hgf : ∀ x : Axes → ℝ, realCoordinateInclusion x ∈
      ball (realCoordinateInclusion a) r → g (realCoordinateInclusion x) = f x) :
    ∃ δ > 0, ∃ F : (Axes → ℂ) → E, DifferentiableOn ℂ F (P.chamberFaceGermTube S a δ) ∧
      ∀ x : Axes → ℝ, realCoordinateInclusion x ∈ P.chamberFaceGermTube S a δ →
        F (realCoordinateInclusion x) = f x := by
  obtain ⟨T, hT, hTf⟩ := P.exists_differentiableOn_chamberFaceTransport ha hA
    (fun x => (hf x).differentiableAt) hODE hg hgf
  obtain ⟨δ, hδ, ρ, _, _, hF, hreal⟩ :=
    P.exists_affineCircleAverage_on_chamberFaceGermTube hr ha hn hf hg hgf hT hTf
  exact ⟨δ, hδ, affineCircleAverage T (P.chamberFaceInwardDirection S) ρ, hF, hreal⟩

end Langlands.RealReductive.ParabolicPair
