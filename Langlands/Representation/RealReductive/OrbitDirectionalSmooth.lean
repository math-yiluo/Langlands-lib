import Langlands.Representation.RealReductive.ExponentialOneParameterLaw
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Geometry.Manifold.LinearLieGroup.ProductCoordinates
import Langlands.Geometry.Manifold.SmoothGroupDifferential

/-!
# Functions on a linear real reductive group with continuous one-parameter derivatives

Let `R : RealReductiveGroup 𝔸 G` and let `F : ι → G → ℂ` be a family of continuous functions
closed under the derivatives along one-parameter subgroups: for every index `i`, every `X` in
the Lie algebra `R.lieAlgebra` and every `y ∈ G`, the function `s ↦ F i (y exp (s X))` has
derivative `F (step X i) y` at `s = 0`. This module proves:

* `hasFDerivAt_expDerivative`: `Z ↦ F i (x exp Z)` is differentiable at `0`, with derivative
  `X ↦ F (step X i) x` (`expDerivative_apply`); in particular `X ↦ F (step X i) x` is real linear
  (`step_add`, `step_smul`);
* `contDiffAt_mul_exp`: `Z ↦ F i (g exp Z)` is `C^∞` at `0`;
* `contMDiff_of_hasDerivAt_exp`: every `F i` is smooth for the exponential charts
  `R.expChartedSpace`, and `groupDirectionalValue_eq_of_hasDerivAt_exp` identifies the invariant
  derivative `Langlands.Geometry.Manifold.groupDirectionalValue` along `X` with `F (step X i)`.

Differentiability at `0` is first proved in the coordinates of the second kind
`t ↦ x ∏ᵢ exp (tᵢ Xᵢ)` (`hasFDerivAt_mul_prodExpG`): the increment telescopes into increments
along single one-parameter subgroups, each controlled by the mean value inequality and the
continuity of the derivatives (`exists_nhds_norm_sub_prodExpG_le`). The inverse function theorem
(`Langlands.LinearLieGroup.IsExpLieAlgebra.exists_prodExp_coord`) then passes to exponential
coordinates. At a point `Z₀` the chart at `g` is related to the chart at `g exp Z₀` by the
smooth transition `expTransition`, which expresses the derivative of `Z ↦ F i (g exp Z)` at
`Z₀` through the values `F (step bⱼ i) (g exp Z₀)` on a basis `(bⱼ)`; induction on the order of
differentiability gives `C^∞`.
-/

noncomputable section

open Filter Topology Set
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-! ### Coordinates of the second kind -/

/-- The ordered product `∏ᵢ exp (tᵢ Xᵢ)` in `G` (coordinates of the second kind). -/
def prodExpG {d : ℕ} (X : Fin d → R.lieAlgebra) (t : Fin d → ℝ) : G :=
  (List.ofFn fun i => R.exp (t i • X i)).prod

/-- The empty product is `1`. -/
theorem prodExpG_zero_dim (X : Fin 0 → R.lieAlgebra) (t : Fin 0 → ℝ) : R.prodExpG X t = 1 := by
  simp [prodExpG]

/-- The product splits off its first factor. -/
theorem prodExpG_succ {d : ℕ} (X : Fin (d + 1) → R.lieAlgebra) (t : Fin (d + 1) → ℝ) :
    R.prodExpG X t = R.exp (t 0 • X 0) * R.prodExpG (fun i => X i.succ) (fun i => t i.succ) := by
  simp [prodExpG, List.ofFn_succ]

/-- A derivative at `0` along `s ↦ y exp (s X)` for every base point `y` is a derivative at
every `s`. -/
theorem hasDerivAt_mul_exp_smul {f : G → ℂ} {f' : G → ℂ} {X : R.lieAlgebra}
    (hd : ∀ y, HasDerivAt (fun s : ℝ => f (y * R.exp (s • X))) (f' y) 0) (y : G) (s : ℝ) :
    HasDerivAt (fun r : ℝ => f (y * R.exp (r • X))) (f' (y * R.exp (s • X))) s := by
  have h : HasDerivAt (fun r : ℝ => f (y * R.exp (s • X) * R.exp ((r - s) • X)))
      (f' (y * R.exp (s • X))) s :=
    HasDerivAt.comp_sub_const (f := fun r : ℝ => f (y * R.exp (s • X) * R.exp (r • X))) s s
      (by rw [sub_self]; exact hd _)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only
  rw [mul_assoc, ← R.exp_add_smul, add_sub_cancel]

/-- `(y, s) ↦ y exp (s X)` is continuous. -/
theorem continuous_mul_exp_smul (X : R.lieAlgebra) :
    Continuous fun p : G × ℝ => p.1 * R.exp (p.2 • X) :=
  continuous_fst.mul (R.continuous_exp.comp (continuous_snd.smul continuous_const))

/-- **Telescoping along coordinates of the second kind.** If `f` has continuous derivatives
`f' i` along `s ↦ y exp (s Xᵢ)` at every point, then near `x` the increment
`f (y ∏ exp (tᵢ Xᵢ)) - f y` is `∑ tᵢ f' i x` up to `ε ∑ |tᵢ|`, uniformly for `y` near `x`. -/
theorem exists_nhds_norm_sub_prodExpG_le (f : G → ℂ) {d : ℕ} (X : Fin d → R.lieAlgebra)
    (f' : Fin d → G → ℂ) (hc : ∀ i, Continuous (f' i))
    (hd : ∀ i y, HasDerivAt (fun s : ℝ => f (y * R.exp (s • X i))) (f' i y) 0)
    (x : G) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x, ∃ δ > 0, ∀ y ∈ U, ∀ t : Fin d → ℝ, (∀ i, |t i| < δ) →
      ‖f (y * R.prodExpG X t) - f y - ∑ i, (t i : ℂ) * f' i x‖ ≤ ε * ∑ i, |t i| := by
  induction d with
  | zero =>
    refine ⟨univ, univ_mem, 1, one_pos, fun y _ t _ => ?_⟩
    simp [prodExpG_zero_dim]
  | succ d ih =>
    obtain ⟨U', hU', δ', hδ', H'⟩ := ih (fun i => X i.succ) (fun i => f' i.succ)
      (fun i => hc i.succ) (fun i => hd i.succ)
    set N : Set G := U' ∩ {z | ‖f' 0 z - f' 0 x‖ < ε} with hN
    have hNx : N ∈ 𝓝 x := inter_mem hU'
      (((hc 0).sub continuous_const).norm.isOpen_preimage _ isOpen_Iio |>.mem_nhds
        (by simpa using hε))
    have hφ := (R.continuous_mul_exp_smul (X 0)).continuousAt (x := (x, 0))
    have hφx : (x, (0 : ℝ)).1 * R.exp ((x, (0 : ℝ)).2 • X 0) = x := by
      simp [exp_zero]
    rw [ContinuousAt, hφx] at hφ
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hφ hNx)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hv
    refine ⟨u, hu, min δ' δ₁, lt_min hδ' hδ₁, fun y hy t ht => ?_⟩
    have hmem : ∀ s ∈ Metric.ball (0 : ℝ) δ₁, y * R.exp (s • X 0) ∈ N := fun s hs =>
      huv (mk_mem_prod hy (hball hs))
    have ht0 : t 0 ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact (ht 0).trans_le (min_le_right _ _)
    have ht' : ∀ i : Fin d, |t i.succ| < δ' := fun i => (ht i.succ).trans_le (min_le_left _ _)
    have h1 := H' (y * R.exp (t 0 • X 0)) (hmem _ ht0).1 _ ht'
    -- the mean value inequality in the first coordinate
    have h2 : ‖(f (y * R.exp (t 0 • X 0)) - ((t 0 : ℝ) : ℂ) * f' 0 x) -
        (f (y * R.exp ((0 : ℝ) • X 0)) - ((0 : ℝ) : ℂ) * f' 0 x)‖ ≤ ε * ‖t 0 - 0‖ := by
      refine (convex_ball (0 : ℝ) δ₁).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ => f (y * R.exp (s • X 0)) - (s : ℂ) * f' 0 x)
        (f' := fun s => f' 0 (y * R.exp (s • X 0)) - f' 0 x) (fun s _ => ?_) (fun s hs => ?_)
        (Metric.mem_ball_self hδ₁) ht0
      · refine HasDerivAt.hasDerivWithinAt ?_
        have hl : HasDerivAt (fun r : ℝ => (r : ℂ) * f' 0 x) (f' 0 x) s := by
          simpa using ((hasDerivAt_id s).ofReal_comp).mul_const (f' 0 x)
        exact (R.hasDerivAt_mul_exp_smul (hd 0) y s).sub hl
      · exact ((hmem s hs).2).le
    simp only [zero_smul, exp_zero, mul_one, Complex.ofReal_zero, zero_mul, sub_zero,
      Real.norm_eq_abs] at h2
    rw [R.prodExpG_succ, ← mul_assoc, Fin.sum_univ_succ, Fin.sum_univ_succ, mul_add]
    calc ‖f (y * R.exp (t 0 • X 0) * R.prodExpG (fun i => X i.succ) fun i => t i.succ) - f y -
          ((t 0 : ℂ) * f' 0 x + ∑ i : Fin d, (t i.succ : ℂ) * f' i.succ x)‖
        = ‖(f (y * R.exp (t 0 • X 0) * R.prodExpG (fun i => X i.succ) fun i => t i.succ) -
            f (y * R.exp (t 0 • X 0)) - ∑ i : Fin d, (t i.succ : ℂ) * f' i.succ x) +
          (f (y * R.exp (t 0 • X 0)) - (t 0 : ℂ) * f' 0 x - f y)‖ := by
          congr 1; ring
      _ ≤ ε * ∑ i : Fin d, |t i.succ| + ε * |t 0| := norm_add_le_of_le h1 h2
      _ = ε * |t 0| + ε * ∑ i : Fin d, |t i.succ| := add_comm _ _

/-- At `t = 0` the product is `1`. -/
@[simp] theorem prodExpG_zero {d : ℕ} (X : Fin d → R.lieAlgebra) : R.prodExpG X 0 = 1 := by
  simp [prodExpG, exp_zero]

/-- The derivative at `0` of `t ↦ f (x ∏ exp (tᵢ Xᵢ))` is `t ↦ ∑ tᵢ f' i x`. -/
theorem hasFDerivAt_mul_prodExpG (f : G → ℂ) {d : ℕ} (X : Fin d → R.lieAlgebra)
    (f' : Fin d → G → ℂ) (hc : ∀ i, Continuous (f' i))
    (hd : ∀ i y, HasDerivAt (fun s : ℝ => f (y * R.exp (s • X i))) (f' i y) 0) (x : G) :
    HasFDerivAt (fun t : Fin d → ℝ => f (x * R.prodExpG X t))
      (∑ i, (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (f' i x)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc0 => ?_
  obtain ⟨U, hU, δ, hδ, H⟩ := R.exists_nhds_norm_sub_prodExpG_le f X f' hc hd x
    (ε := c / (d + 1)) (by positivity)
  have hev : ∀ᶠ t : Fin d → ℝ in 𝓝 0, ∀ i, |t i| < δ := by
    rw [eventually_all]
    intro i
    exact ((continuous_apply i).abs.tendsto (0 : Fin d → ℝ)).eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hev] with t ht
  have h := H x (mem_of_mem_nhds hU) t ht
  have hL : (∑ i, (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (f' i x)) t =
      ∑ i, (t i : ℂ) * f' i x := by
    simp [Complex.real_smul]
  simp only [zero_add, prodExpG_zero, mul_one, hL]
  have key : ∀ n : ℝ, 0 ≤ n → (∀ i, |t i| ≤ n) → c / (d + 1) * ∑ i, |t i| ≤ c * n := by
    intro n hn hti
    have hsum : ∑ i, |t i| ≤ d * n := by
      calc ∑ i, |t i| ≤ ∑ _i : Fin d, n := Finset.sum_le_sum fun i _ => hti i
        _ = d * n := by simp
    have hd1 : (d : ℝ) / (d + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc c / (d + 1) * ∑ i, |t i| ≤ c / (d + 1) * (d * n) := by gcongr
      _ = c * ((d : ℝ) / (d + 1)) * n := by ring
      _ ≤ c * 1 * n := by gcongr
      _ = c * n := by ring
  refine h.trans (key _ (norm_nonneg _) fun i => ?_)
  simpa [Real.norm_eq_abs] using norm_le_pi_norm t i

section Normed

local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸

/-- `rangeEquiv` carries `R.exp` to the exponential of the image of `G` in `𝔸ˣ`. -/
theorem rangeEquiv_exp (Y : R.lieAlgebra) : R.rangeEquiv (R.exp Y) = R.isExpLieAlgebra.expG Y :=
  R.rangeEquiv.apply_symm_apply _

/-- `rangeEquiv` carries `R.prodExpG` to the coordinates of the second kind of the image. -/
theorem rangeEquiv_prodExpG {d : ℕ} (X : Fin d → R.lieAlgebra) (t : Fin d → ℝ) :
    R.rangeEquiv (R.prodExpG X t) = R.isExpLieAlgebra.prodExp X t := by
  simp only [prodExpG, IsExpLieAlgebra.prodExp, map_list_prod, List.map_ofFn,
    Function.comp_def, rangeEquiv_exp]

/-- **Differentiability in exponential coordinates.** If `F` has continuous derivatives `F' X`
along `s ↦ y exp (s X)` at every point, then `Z ↦ F (x exp Z)` is differentiable at `0`. The
proof writes `exp Z` in coordinates of the second kind (inverse function theorem,
`IsExpLieAlgebra.exists_prodExp_coord`) and uses `hasFDerivAt_mul_prodExpG`. -/
theorem exists_hasFDerivAt_mul_exp (F : G → ℂ) (F' : R.lieAlgebra → G → ℂ)
    (hc : ∀ X, Continuous (F' X))
    (hd : ∀ X y, HasDerivAt (fun s : ℝ => F (y * R.exp (s • X))) (F' X y) 0) (x : G) :
    ∃ L : R.lieAlgebra →L[ℝ] ℂ, HasFDerivAt (fun Z : R.lieAlgebra => F (x * R.exp Z)) L 0 := by
  set h := R.isExpLieAlgebra
  let b : Module.Basis (Fin (Module.finrank ℝ R.lieAlgebra)) ℝ R.lieAlgebra :=
    Module.finBasis ℝ R.lieAlgebra
  obtain ⟨S, T, ψ, hS, hT, h0S, hPST, hψTS, hψP, hPψ, hψc, hSN⟩ :=
    h.exists_prodExp_coord (𝔤 := R.lieAlgebra.toSubmodule) b
  have hP0 : prodExpCoord b 0 = 0 := prodExpCoord_zero b
  have h0T : (0 : Fin _ → ℝ) ∈ T := hP0 ▸ hPST h0S
  have hψ0 : ψ 0 = 0 := by simpa [hP0] using hψP 0 h0S
  have hψd : DifferentiableAt ℝ ψ 0 :=
    (hψc.contDiffAt (hT.mem_nhds h0T)).differentiableAt (by simp)
  let e : R.lieAlgebra →L[ℝ] (Fin (Module.finrank ℝ R.lieAlgebra) → ℝ) :=
    (b.equivFun.toContinuousLinearEquiv :
      R.lieAlgebra ≃L[ℝ] (Fin (Module.finrank ℝ R.lieAlgebra) → ℝ))
  let bG : Fin _ → R.lieAlgebra := fun i => b i
  have hΦ := R.hasFDerivAt_mul_prodExpG F bG (fun i => F' (bG i)) (fun i => hc _)
    (fun i => hd _) x
  have hlog : ∀ Z : R.lieAlgebra, (Z : 𝔸) ∈ h.nhd →
      logCoord b (NormedSpace.exp (Z : 𝔸)) = e Z := by
    intro Z hZ
    simp only [logCoord, h.symm_exp hZ]
    exact congrArg _ (subspaceProj_coe _ Z)
  have hev : ∀ᶠ Z : R.lieAlgebra in 𝓝 0,
      F (x * R.exp Z) = F (x * R.prodExpG bG (ψ (e Z))) := by
    have h1 : {Z : R.lieAlgebra | (Z : 𝔸) ∈ h.nhd} ∈ 𝓝 0 :=
      (h.isOpen_nhd.preimage continuous_subtype_val).mem_nhds (by simpa using h.zero_mem_nhd)
    have h2 : {Z : R.lieAlgebra | e Z ∈ T} ∈ 𝓝 0 :=
      (hT.preimage e.continuous).mem_nhds (by simpa using h0T)
    filter_upwards [h1, h2] with Z hZ1 hZ2
    congr 2
    apply R.rangeEquiv.injective
    rw [rangeEquiv_exp, rangeEquiv_prodExpG]
    have hy : (((h.expG Z : R.toUnits.range) : 𝔸ˣ) : 𝔸) ∈ h.nhdOne := h.exp_mem_nhdOne hZ1
    have hyT : logCoord b (((h.expG Z : R.toUnits.range) : 𝔸ˣ) : 𝔸) ∈ T := by
      rw [IsExpLieAlgebra.coe_expG, hlog Z hZ1]; exact hZ2
    have := h.prodExp_coord_eq b hPψ (fun w hw => hSN _ (hψTS hw)) hy hyT
    rw [IsExpLieAlgebra.coe_expG, hlog Z hZ1] at this
    exact this.symm
  have hψ' : HasFDerivAt ψ (fderiv ℝ ψ 0) (e 0) := by
    rw [map_zero]; exact hψd.hasFDerivAt
  have hψe : HasFDerivAt (fun Z => ψ (e Z)) ((fderiv ℝ ψ 0).comp e) 0 :=
    hψ'.comp (0 : R.lieAlgebra) e.hasFDerivAt
  have hΦ' : HasFDerivAt (fun t => F (x * R.prodExpG bG t))
      (∑ i, (ContinuousLinearMap.proj i : (Fin _ → ℝ) →L[ℝ] ℝ).smulRight (F' (bG i) x))
      (ψ (e 0)) := by
    rw [map_zero, hψ0]; exact hΦ
  have hall := hΦ'.comp (0 : R.lieAlgebra) hψe
  exact ⟨_, hall.congr_of_eventuallyEq hev⟩


/-! ### The transition between exponential charts -/

private theorem exp_neg_mul_exp (a : 𝔸) : NormedSpace.exp (-a) * NormedSpace.exp a = 1 := by
  rw [← exp_add_of_commute' ((Commute.refl a).neg_left), neg_add_cancel, NormedSpace.exp_zero]

private theorem exp_mul_exp_neg (a : 𝔸) : NormedSpace.exp a * NormedSpace.exp (-a) = 1 := by
  rw [← exp_add_of_commute' ((Commute.refl a).neg_right), add_neg_cancel, NormedSpace.exp_zero]

/-- The transition `(Z₀, Z) ↦ log (exp (-Z₀) exp Z)` between the exponential charts at `g` and
at `g exp Z₀`, with the local logarithm of `expPartialHomeomorph` projected to the Lie
algebra. -/
def expTransition (Z₀ Z : R.lieAlgebra) : R.lieAlgebra :=
  subspaceProj R.lieAlgebra.toSubmodule
    ((expPartialHomeomorph 𝔸).symm (NormedSpace.exp (-(Z₀ : 𝔸)) * NormedSpace.exp (Z : 𝔸)))

/-- `Θ Z₀ Z₀ = 0`. -/
theorem expTransition_self (Z₀ : R.lieAlgebra) : R.expTransition Z₀ Z₀ = 0 := by
  simp [expTransition, exp_neg_mul_exp, expPartialHomeomorph_symm_one]

/-- Where `exp (-Z₀) exp Z` is close to `1`, `exp Z = exp Z₀ exp (Θ Z₀ Z)`. -/
theorem exp_eq_mul_exp_expTransition {Z₀ Z : R.lieAlgebra}
    (h : NormedSpace.exp (-(Z₀ : 𝔸)) * NormedSpace.exp (Z : 𝔸) ∈ R.isExpLieAlgebra.nhdOne) :
    R.exp Z = R.exp Z₀ * R.exp (R.expTransition Z₀ Z) := by
  set hE := R.isExpLieAlgebra
  let y : R.toUnits.range := hE.expG (-Z₀) * hE.expG Z
  have hy : ((y : 𝔸ˣ) : 𝔸) = NormedSpace.exp (-(Z₀ : 𝔸)) * NormedSpace.exp (Z : 𝔸) := by
    simp [y]
  have hmem := hE.symm_mem_lie (x := y) (hy ▸ h)
  rw [hy] at hmem
  have hΘ : ((R.expTransition Z₀ Z : R.lieAlgebra) : 𝔸) =
      (expPartialHomeomorph 𝔸).symm (NormedSpace.exp (-(Z₀ : 𝔸)) * NormedSpace.exp (Z : 𝔸)) :=
    subspaceProj_of_mem hmem
  have hexp : NormedSpace.exp ((R.expTransition Z₀ Z : R.lieAlgebra) : 𝔸) =
      NormedSpace.exp (-(Z₀ : 𝔸)) * NormedSpace.exp (Z : 𝔸) := by
    rw [hΘ]; exact hE.exp_symm h
  apply R.toUnits_injective
  apply Units.ext
  rw [map_mul, Units.val_mul, coe_toUnits_exp, coe_toUnits_exp, coe_toUnits_exp, hexp,
    ← mul_assoc, exp_mul_exp_neg, one_mul]

/-- `Z ↦ Θ Z₀ Z` is smooth at `Z₀`. -/
theorem contDiffAt_expTransition (Z₀ : R.lieAlgebra) :
    ContDiffAt ℝ ∞ (R.expTransition Z₀) Z₀ := by
  have hs : IsOpen {Z : R.lieAlgebra | NormedSpace.exp (-(Z₀ : 𝔸)) * NormedSpace.exp (Z : 𝔸) ∈
      (expPartialHomeomorph 𝔸).target} :=
    (expPartialHomeomorph 𝔸).open_target.preimage
      (continuous_const.mul ((contDiff_exp (n := 0) 𝔸).continuous.comp continuous_subtype_val))
  have hmem : Z₀ ∈ {Z : R.lieAlgebra | NormedSpace.exp (-(Z₀ : 𝔸)) * NormedSpace.exp (Z : 𝔸) ∈
      (expPartialHomeomorph 𝔸).target} := by
    simp [exp_neg_mul_exp, one_mem_expPartialHomeomorph_target]
  exact (IsExpLieAlgebra.contDiffOn_proj_symm_mul_exp (𝔤 := R.lieAlgebra.toSubmodule) _ _
    (fun X hX => hX)).contDiffAt (hs.mem_nhds hmem)

/-- `(Z₀, Z) ↦ Θ Z₀ Z` is smooth at `(0, 0)`. -/
theorem contDiffAt_uncurry_expTransition :
    ContDiffAt ℝ ∞ (Function.uncurry R.expTransition) (0, 0) := by
  have hι : ContDiff ℝ ∞ (fun Z : R.lieAlgebra => (Z : 𝔸)) :=
    R.lieAlgebra.toSubmodule.subtypeL.contDiff
  have h1 : ContDiff ℝ ∞ (fun p : R.lieAlgebra × R.lieAlgebra => (p.1 : 𝔸)) :=
    hι.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : R.lieAlgebra × R.lieAlgebra => (p.2 : 𝔸)) :=
    hι.comp contDiff_snd
  have hm : ContDiff ℝ ∞ (fun p : R.lieAlgebra × R.lieAlgebra =>
      NormedSpace.exp (-(p.1 : 𝔸)) * NormedSpace.exp (p.2 : 𝔸)) :=
    ((contDiff_exp 𝔸).comp h1.neg).mul ((contDiff_exp 𝔸).comp h2)
  have hlog : ContDiffAt ℝ ∞ (expPartialHomeomorph 𝔸).symm
      ((fun p : R.lieAlgebra × R.lieAlgebra =>
        NormedSpace.exp (-(p.1 : 𝔸)) * NormedSpace.exp (p.2 : 𝔸)) (0, 0)) := by
    have h1 : (fun p : R.lieAlgebra × R.lieAlgebra =>
        NormedSpace.exp (-(p.1 : 𝔸)) * NormedSpace.exp (p.2 : 𝔸)) (0, 0) = 1 := by simp
    rw [h1]
    exact (contDiffOn_expPartialHomeomorph_symm 𝔸).contDiffAt
      ((expPartialHomeomorph 𝔸).open_target.mem_nhds (one_mem_expPartialHomeomorph_target 𝔸))
  exact (subspaceProj R.lieAlgebra.toSubmodule).contDiff.contDiffAt.comp _
    (hlog.comp (f := fun p : R.lieAlgebra × R.lieAlgebra =>
      NormedSpace.exp (-(p.1 : 𝔸)) * NormedSpace.exp (p.2 : 𝔸)) _ hm.contDiffAt)

/-- The derivative of `Θ Z₀` at `Z₀` depends smoothly on `Z₀` near `0`. -/
theorem contDiffAt_fderiv_expTransition (n : ℕ) :
    ContDiffAt ℝ n (fun Z₀ : R.lieAlgebra => fderiv ℝ (R.expTransition Z₀) Z₀) 0 :=
  ContDiffAt.fderiv (f := R.expTransition) (g := id) R.contDiffAt_uncurry_expTransition
    contDiffAt_id (by exact_mod_cast le_top)

/-! ### Families closed under one-parameter derivatives -/

section Family

variable {ι : Type*} (F : ι → G → ℂ) (step : R.lieAlgebra → ι → ι)

/-- A derivative of `Z ↦ F i (x exp Z)` at `0` takes the value `F (step X i) x` at `X`. -/
theorem apply_eq_of_hasFDerivAt
    (hd : ∀ i X y, HasDerivAt (fun s : ℝ => F i (y * R.exp (s • X))) (F (step X i) y) 0)
    {i : ι} {x : G} {L : R.lieAlgebra →L[ℝ] ℂ}
    (hL : HasFDerivAt (fun Z : R.lieAlgebra => F i (x * R.exp Z)) L 0) (X : R.lieAlgebra) :
    L X = F (step X i) x := by
  let ℓ : ℝ →L[ℝ] R.lieAlgebra := (ContinuousLinearMap.id ℝ ℝ).smulRight X
  have hL' : HasFDerivAt (fun Z : R.lieAlgebra => F i (x * R.exp Z)) L (ℓ 0) := by
    rw [map_zero]; exact hL
  have h1 : HasDerivAt (fun s : ℝ => F i (x * R.exp (s • X))) (L X) 0 := by
    have h2 := (hL'.comp (0 : ℝ) ℓ.hasFDerivAt).hasDerivAt
    simp only [ContinuousLinearMap.comp_apply, ℓ, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, one_smul] at h2
    exact h2
  exact h1.unique (hd i X x)

/-- The basis-coordinate form of the derivative: `X ↦ ∑ⱼ bⱼ*(X) F (step bⱼ i) x`, for the
basis `Module.finBasis ℝ R.lieAlgebra`. -/
def expDerivative (i : ι) (x : G) : R.lieAlgebra →L[ℝ] ℂ :=
  ∑ j, (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ R.lieAlgebra).coord j)).smulRight
    (F (step (Module.finBasis ℝ R.lieAlgebra j) i) x)

variable (hc : ∀ i, Continuous (F i))
  (hd : ∀ i X y, HasDerivAt (fun s : ℝ => F i (y * R.exp (s • X))) (F (step X i) y) 0)
include hc hd

/-- **Differentiability in the exponential chart**: `Z ↦ F i (x exp Z)` has derivative
`R.expDerivative F step i x` at `0`. -/
theorem hasFDerivAt_expDerivative (i : ι) (x : G) :
    HasFDerivAt (fun Z : R.lieAlgebra => F i (x * R.exp Z)) (R.expDerivative F step i x) 0 := by
  obtain ⟨L, hL⟩ := R.exists_hasFDerivAt_mul_exp (F i) (fun X => F (step X i))
    (fun X => hc _) (fun X => hd i X) x
  convert hL using 1
  let b := Module.finBasis ℝ R.lieAlgebra
  refine ContinuousLinearMap.coe_injective (b.ext fun j => ?_)
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    R.apply_eq_of_hasFDerivAt F step hd hL]
  simp [expDerivative, b, Finsupp.single_apply]

/-- The one-parameter derivatives are real linear in the direction. -/
theorem expDerivative_apply (i : ι) (x : G) (X : R.lieAlgebra) :
    R.expDerivative F step i x X = F (step X i) x :=
  R.apply_eq_of_hasFDerivAt F step hd (R.hasFDerivAt_expDerivative F step hc hd i x) X

/-- Additivity of the one-parameter derivatives in the direction. -/
theorem step_add (i : ι) (x : G) (X Y : R.lieAlgebra) :
    F (step (X + Y) i) x = F (step X i) x + F (step Y i) x := by
  rw [← R.expDerivative_apply F step hc hd, ← R.expDerivative_apply F step hc hd,
    ← R.expDerivative_apply F step hc hd, map_add]

/-- Real homogeneity of the one-parameter derivatives in the direction. -/
theorem step_smul (i : ι) (x : G) (c : ℝ) (X : R.lieAlgebra) :
    F (step (c • X) i) x = (c : ℂ) * F (step X i) x := by
  rw [← R.expDerivative_apply F step hc hd, ← R.expDerivative_apply F step hc hd, map_smul,
    Complex.real_smul]

/-- The derivative of `Z ↦ F i (g exp Z)` at every point `Z₀`, through the transition
`R.expTransition Z₀`. -/
theorem hasFDerivAt_mul_exp (i : ι) (g : G) (Z₀ : R.lieAlgebra) :
    HasFDerivAt (fun Z : R.lieAlgebra => F i (g * R.exp Z))
      ((R.expDerivative F step i (g * R.exp Z₀)).comp (fderiv ℝ (R.expTransition Z₀) Z₀)) Z₀ := by
  have hΘ : HasFDerivAt (R.expTransition Z₀) (fderiv ℝ (R.expTransition Z₀) Z₀) Z₀ :=
    ((R.contDiffAt_expTransition Z₀).differentiableAt (by simp)).hasFDerivAt
  have hE : HasFDerivAt (fun W : R.lieAlgebra => F i ((g * R.exp Z₀) * R.exp W))
      (R.expDerivative F step i (g * R.exp Z₀)) (R.expTransition Z₀ Z₀) := by
    rw [R.expTransition_self]; exact R.hasFDerivAt_expDerivative F step hc hd i _
  have hopen : IsOpen {Z : R.lieAlgebra |
      NormedSpace.exp (-(Z₀ : 𝔸)) * NormedSpace.exp (Z : 𝔸) ∈ R.isExpLieAlgebra.nhdOne} :=
    R.isExpLieAlgebra.isOpen_nhdOne.preimage
      (continuous_const.mul ((contDiff_exp (n := 0) 𝔸).continuous.comp continuous_subtype_val))
  have hmem : Z₀ ∈ {Z : R.lieAlgebra |
      NormedSpace.exp (-(Z₀ : 𝔸)) * NormedSpace.exp (Z : 𝔸) ∈ R.isExpLieAlgebra.nhdOne} := by
    simp [exp_neg_mul_exp, R.isExpLieAlgebra.one_mem_nhdOne]
  have hev : (fun Z : R.lieAlgebra => F i (g * R.exp Z)) =ᶠ[𝓝 Z₀]
      fun Z => F i ((g * R.exp Z₀) * R.exp (R.expTransition Z₀ Z)) := by
    filter_upwards [hopen.mem_nhds hmem] with Z hZ
    rw [mul_assoc, ← R.exp_eq_mul_exp_expTransition hZ]
  have hcomp := hE.comp Z₀ hΘ
  exact hcomp.congr_of_eventuallyEq hev

/-- `Z ↦ F i (g exp Z)` is `C^n` at `0` for every `n`, by induction on `n` for all `i` and `g`. -/
theorem contDiffAt_mul_exp_nat (n : ℕ) :
    ∀ (i : ι) (g : G), ContDiffAt ℝ n (fun Z : R.lieAlgebra => F i (g * R.exp Z)) 0 := by
  induction n with
  | zero =>
    intro i g
    exact (contDiff_zero.mpr ((hc i).comp (continuous_const.mul R.continuous_exp))).contDiffAt
  | succ n ih =>
    intro i g
    rw [Nat.cast_succ]
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun Z₀ =>
      (R.expDerivative F step i (g * R.exp Z₀)).comp (fderiv ℝ (R.expTransition Z₀) Z₀),
      ⟨univ, univ_mem, fun Z₀ _ => R.hasFDerivAt_mul_exp F step hc hd i g Z₀⟩, ?_⟩
    refine ContDiffAt.clm_comp ?_ (R.contDiffAt_fderiv_expTransition n)
    simp only [expDerivative]
    refine ContDiffAt.sum fun j _ => ?_
    exact contDiffAt_const.smulRight (ih _ g)

/-- **Smoothness in exponential coordinates**: `Z ↦ F i (g exp Z)` is `C^∞` at `0`. -/
theorem contDiffAt_mul_exp (i : ι) (g : G) :
    ContDiffAt ℝ ∞ (fun Z : R.lieAlgebra => F i (g * R.exp Z)) 0 :=
  contDiffAt_infty.mpr fun n => R.contDiffAt_mul_exp_nat F step hc hd n i g

end Family

/-! ### Smoothness on `G` for the exponential charts -/

section Manifold

/-- The exponential chart at `g` sends `g` to `0`. -/
theorem expChart_self (g : G) : R.expChart g g = 0 :=
  R.isExpLieAlgebra.chart_self (R.rangeEquiv g)

/-- The extended exponential chart at `g` sends `g` to `0`. -/
theorem extChartAt_self (g : G) :
    letI := R.expChartedSpace
    extChartAt 𝓘(ℝ, R.lieAlgebra) g g = 0 := by
  let := R.expChartedSpace
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
    Function.id_comp]
  exact R.expChart_self g

/-- The inverse of the extended exponential chart at `g` is `Y ↦ g exp Y`. -/
theorem extChartAt_symm_apply (g : G) (Y : R.lieAlgebra) :
    letI := R.expChartedSpace
    (extChartAt 𝓘(ℝ, R.lieAlgebra) g).symm Y = g * R.exp Y := by
  let := R.expChartedSpace
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
    Function.comp_apply, id]
  exact R.expChart_symm_apply g Y

/-- Smoothness at `g` for the exponential charts of `G` is smoothness at `0` of
`Y ↦ f (g exp Y)`. -/
theorem contMDiffAt_iff_contDiffAt_mul_exp {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {n : WithTop ℕ∞} {f : G → E'} {g : G} :
    (letI := R.expChartedSpace; ContMDiffAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, E') n f g) ↔
      ContDiffAt ℝ n (fun Y : R.lieAlgebra => f (g * R.exp Y)) 0 := by
  let := R.expChartedSpace
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  have e2 : f ∘ (extChartAt 𝓘(ℝ, R.lieAlgebra) g).symm =
      fun Y : R.lieAlgebra => f (g * R.exp Y) := by
    funext Y
    simp only [Function.comp_apply, R.extChartAt_symm_apply]
  rw [R.extChartAt_self, e2, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]

local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

variable {ι : Type*} (F : ι → G → ℂ) (step : R.lieAlgebra → ι → ι)
  (hc : ∀ i, Continuous (F i))
  (hd : ∀ i X y, HasDerivAt (fun s : ℝ => F i (y * R.exp (s • X))) (F (step X i) y) 0)
include hc hd

/-- **Functions with continuous one-parameter derivatives of all orders are smooth.** If a
family `F` of continuous functions on `G` is closed under the derivatives along the
one-parameter subgroups (`d/ds F i (y exp (s X)) = F (step X i) y` at `s = 0`, for every `y`),
then every `F i` is smooth for the exponential charts of `G`. -/
theorem contMDiff_of_hasDerivAt_exp (i : ι) :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (F i) := fun g =>
  R.contMDiffAt_iff_contDiffAt_mul_exp.mpr (R.contDiffAt_mul_exp F step hc hd i g)

/-- For such a family, the invariant derivative `groupDirectionalValue` along `X` (through
`R.expChartLieEquiv`) is the one-parameter derivative `F (step X i)`. -/
theorem groupDirectionalValue_eq_of_hasDerivAt_exp (X : R.lieAlgebra) (i : ι) (g : G) :
    Langlands.Geometry.Manifold.groupDirectionalValue 𝓘(ℝ, R.lieAlgebra) (R.expChartLieEquiv X)
      (F i) g = F (step X i) g := by
  have hm : HasMFDerivAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) (fun y : G => F i (g * y)) 1
      (R.expDerivative F step i g) := by
    refine ⟨((hc i).comp (continuous_const.mul continuous_id)).continuousAt, ?_⟩
    have e2 : writtenInExtChartAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) (1 : G) (fun y : G => F i (g * y)) =
        fun Y : R.lieAlgebra => F i (g * R.exp Y) := by
      funext Y
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.comp_apply, id, R.extChartAt_symm_apply, one_mul]
    rw [e2, R.extChartAt_self, modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ]
    exact R.hasFDerivAt_expDerivative F step hc hd i g
  have h := hm.mfderiv
  unfold Langlands.Geometry.Manifold.groupDirectionalValue mvfderiv
  rw [h]
  exact R.expDerivative_apply F step hc hd i g X

end Manifold

end Normed

end Langlands.RealReductive.RealReductiveGroup
