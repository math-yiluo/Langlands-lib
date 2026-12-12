import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Langlands.Representation.RealReductive.CartanCoverExponential
import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate

/-!
# One-sided limits of derivatives on the ρ-cover

Derivatives along the lifted exponential curves of the ρ-cover are iterated directional
derivatives of the function `Z ↦ F(x · exp~ Z)` on `𝔥 ∩ ⁰𝔤`. A function that is smooth on
`H̃''` and whose next derivative along `T` is bounded there has one-sided limits along
`t ↦ x exp~(tT)` at the ends of every interval of regular points, and near a point on the wall
of exactly one imaginary root `α` with `Im α(T) = 1` the curve consists of regular points.
-/

set_option autoImplicit false

noncomputable section

open Filter Set Topology
open scoped ContDiff ENNReal NNReal

namespace Langlands.RealReductive

universe u v

section LineDeriv

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Iterated directional derivatives** along a word `[Y₁, …, Y_k]`:
`D_{Y₁} ⋯ D_{Y_k} φ`, with `D_Y ψ (Z) = d/dt ψ(Z + tY)` at `t = 0`. -/
def wordLineDeriv (w : List W) (φ : W → ℂ) : W → ℂ :=
  w.foldr (fun Y ψ Z => deriv (fun t : ℝ => ψ (Z + t • Y)) 0) φ

theorem wordLineDeriv_cons (Y : W) (w : List W) (φ : W → ℂ) :
    wordLineDeriv (Y :: w) φ =
      fun Z => deriv (fun t : ℝ => wordLineDeriv w φ (Z + t • Y)) 0 :=
  rfl

/-- Iterated directional derivatives depend only on the germ. -/
theorem wordLineDeriv_congr {φ ψ : W → ℂ} {Z : W} (h : φ =ᶠ[𝓝 Z] ψ) (w : List W) :
    wordLineDeriv w φ =ᶠ[𝓝 Z] wordLineDeriv w ψ := by
  induction w with
  | nil => exact h
  | cons Y w ih =>
    filter_upwards [ih.eventuallyEq_nhds] with Z' hZ'
    rw [wordLineDeriv_cons, wordLineDeriv_cons]
    apply Filter.EventuallyEq.deriv_eq
    have hc : Tendsto (fun t : ℝ => Z' + t • Y) (𝓝 0) (𝓝 Z') := by
      have hcont : Continuous (fun t : ℝ => Z' + t • Y) := by fun_prop
      simpa using hcont.tendsto 0
    exact hc.eventually hZ'

/-- At a point of differentiability, the directional derivative is the Fréchet derivative. -/
theorem wordLineDeriv_cons_eq_fderiv {w : List W} {φ : W → ℂ} {Z : W}
    (h : DifferentiableAt ℝ (wordLineDeriv w φ) Z) (Y : W) :
    wordLineDeriv (Y :: w) φ Z = fderiv ℝ (wordLineDeriv w φ) Z Y := by
  rw [wordLineDeriv_cons]
  have hl : HasDerivAt (fun t : ℝ => Z + t • Y) Y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add Z
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).deriv

/-- Iterated directional derivatives of a smooth function on an open set are smooth there. -/
theorem contDiffOn_wordLineDeriv {φ : W → ℂ} {S : Set W} (hS : IsOpen S)
    (hφ : ContDiffOn ℝ ∞ φ S) : ∀ w : List W, ContDiffOn ℝ ∞ (wordLineDeriv w φ) S
  | [] => hφ
  | Y :: w => by
    have hd := (contDiffOn_infty_iff_fderiv_of_isOpen hS).1 (contDiffOn_wordLineDeriv hS hφ w)
    refine (hd.2.clm_apply (contDiffOn_const (c := Y))).congr fun Z hZ => ?_
    exact wordLineDeriv_cons_eq_fderiv ((hd.1 Z hZ).differentiableAt (hS.mem_nhds hZ)) Y

end LineDeriv

/-- A function on an open interval with bounded derivative has limits at both ends. -/
theorem exists_tendsto_of_hasDerivAt_Ioo {f f' : ℝ → ℂ} {a b M : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hM : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ M) :
    (∃ L, Tendsto f (𝓝[Ioo a b] a) (𝓝 L)) ∧ (∃ L, Tendsto f (𝓝[Ioo a b] b) (𝓝 L)) := by
  have hlip : LipschitzOnWith M.toNNReal f (Ioo a b) :=
    Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Ioo a b)
      (fun t ht => (hf t ht).hasDerivWithinAt) fun t ht => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
        exact (hM t ht).trans (le_max_left _ _)
  have key : ∀ c ∈ Icc a b, ∃ L, Tendsto f (𝓝[Ioo a b] c) (𝓝 L) := by
    intro c hc
    have hne : (𝓝[Ioo a b] c).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
      exact hc
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, ?_⟩)
    intro ε hε
    set K : ℝ := (M.toNNReal : ℝ)
    have hK : 0 ≤ K := NNReal.coe_nonneg _
    let η : ℝ := ε / (2 * (K + 1))
    have hη : 0 < η := div_pos hε (by positivity)
    refine ⟨f '' (Ioo a b ∩ Metric.ball c η), ?_, ?_⟩
    · exact mem_map.2 (mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds c hη))
        (subset_preimage_image f _))
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
      have h1 := hlip.dist_le_mul u hu.1 w hw.1
      have h2 : dist u w < 2 * η := by
        calc dist u w ≤ dist u c + dist w c := dist_triangle_right u w c
          _ < η + η := add_lt_add hu.2 hw.2
          _ = 2 * η := by ring
      have h3 : K * (2 * η) < ε := by
        have : K * (2 * η) = ε * (K / (K + 1)) := by
          simp only [η]; field_simp
        rw [this]
        have : K / (K + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
        nlinarith
      calc dist (f u) (f w) ≤ K * dist u w := h1
        _ ≤ K * (2 * η) := mul_le_mul_of_nonneg_left h2.le hK
        _ < ε := h3
  exact ⟨key a (left_mem_Icc.2 hab.le), key b (right_mem_Icc.2 hab.le)⟩

/-- `exp(it) ≠ 1` for `0 < |t| < 2π`. -/
theorem exp_mul_I_ne_one {t : ℝ} (h0 : t ≠ 0) (h : |t| < 2 * Real.pi) :
    Complex.exp (t * Complex.I) ≠ 1 := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 he
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_zero, zero_mul, add_zero, Complex.intCast_re, Complex.intCast_im, mul_one,
    Complex.re_ofNat, Complex.im_ofNat, sub_zero, Complex.mul_re] at him
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at him
    exact h0 him
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  have hpi := Real.pi_pos
  have : |t| = |(n : ℝ)| * (2 * Real.pi) := by
    rw [him]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  nlinarith

namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open private rhoCoverExpOfRoots_add from Langlands.Representation.RealReductive.CartanCoverExponential

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- The coordinates `(h, z) ∈ ⁰G × ℂ` of a point of the ρ-cover. -/
def rhoCoverCoordinates {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (y : R.rhoCover 𝔥 P) : R.zeroGroup × ℂ :=
  (((y : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup), (((y : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ))

theorem rhoCoverExtend_rhoCoverCoordinates {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (F : R.rhoCover 𝔥 P → ℂ) (y : R.rhoCover 𝔥 P) :
    R.rhoCoverExtend 𝔥 P F (rhoCoverCoordinates y) = F y := by
  classical
  have hj : Function.Injective (rhoCoverCoordinates (R := R) (𝔥 := 𝔥) (P := P)) := by
    intro x z heq
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst heq))
      (Units.ext (congrArg Prod.snd heq)))
  change (if h : ∃ x, rhoCoverCoordinates x = rhoCoverCoordinates y then F h.choose else 0) = _
  split
  · rename_i h
    rw [hj h.choose_spec]
  · rename_i h
    exact (h ⟨y, rfl⟩).elim

section Cover

variable (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : ∀ α ∈ P, R.IsCartanRoot 𝔥 α)

include hR h𝔥 hP

/-- The lifted exponential curve through a point of the ρ-cover is its product with the cover
exponential. -/
theorem rhoCoverCurve_eq_rhoCoverCoordinates (y : R.rhoCover 𝔥 P)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    R.rhoCoverCurve 𝔥 P (y : R.cartanSubgroup 𝔥 × ℂˣ) Y =
      rhoCoverCoordinates (y * rhoCoverExpOfRoots hR h𝔥 hP Y) :=
  rfl

theorem rhoCoverExtend_rhoCoverCurve_eq_mul_expOfRoots (F : R.rhoCover 𝔥 P → ℂ) (y : R.rhoCover 𝔥 P)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    R.rhoCoverExtend 𝔥 P F (R.rhoCoverCurve 𝔥 P (y : R.cartanSubgroup 𝔥 × ℂˣ) Y) =
      F (y * rhoCoverExpOfRoots hR h𝔥 hP Y) := by
  rw [rhoCoverCurve_eq_rhoCoverCoordinates hR h𝔥 hP, rhoCoverExtend_rhoCoverCoordinates]

/-- The iterated derivative `∂(u) F` at `x exp~ Z` is the iterated directional derivative at
`Z` of `Z ↦ F(x exp~ Z)`. -/
theorem rhoCoverIteratedDerivative_mul_exp (F : R.rhoCover 𝔥 P → ℂ) (x : R.rhoCover 𝔥 P)
    (w : List (R.cartanZeroLieAlgebra 𝔥)) (Z : R.cartanZeroLieAlgebra 𝔥) :
    R.rhoCoverIteratedDerivative 𝔥 P w F (x * rhoCoverExpOfRoots hR h𝔥 hP Z) =
      wordLineDeriv w (fun Z => F (x * rhoCoverExpOfRoots hR h𝔥 hP Z)) Z := by
  induction w generalizing Z with
  | nil => rfl
  | cons Y w ih =>
    change R.rhoCoverDerivative 𝔥 P Y (R.rhoCoverIteratedDerivative 𝔥 P w F)
        (x * rhoCoverExpOfRoots hR h𝔥 hP Z) =
      deriv (fun t : ℝ => wordLineDeriv w (fun Z => F (x * rhoCoverExpOfRoots hR h𝔥 hP Z))
        (Z + t • Y)) 0
    unfold rhoCoverDerivative
    congr 1
    funext t
    rw [rhoCoverExtend_rhoCoverCurve_eq_mul_expOfRoots hR h𝔥 hP, mul_assoc, ← rhoCoverExpOfRoots_add, ih]

/-- `ξ_β(h exp Z) = ξ_β(h) e^{β(Z)}` on the ρ-cover. -/
theorem cartanRootCharacter_mul_exp (x : R.rhoCover 𝔥 P) {β : 𝔥 →ₗ[ℝ] ℂ}
    (hβ : R.IsCartanRoot 𝔥 β) (Z : R.cartanZeroLieAlgebra 𝔥) :
    ((R.cartanRootCharacter 𝔥 β
        ((x * rhoCoverExpOfRoots hR h𝔥 hP Z : R.rhoCover 𝔥 P) :
          R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) =
      ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) *
        Complex.exp (β (R.cartanZeroToCartan 𝔥 Z)) := by
  change ((R.cartanRootCharacter 𝔥 β ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 *
      R.cartanZeroExpToSubgroup hR h𝔥.1 Z) : ℂˣ) : ℂ) = _
  rw [map_mul, Units.val_mul, R.cartanRootCharacter_cartanZeroExp hR h𝔥 hβ Z]

/-- The exponential coordinates of the regular points near `x` form an open set. -/
theorem isOpen_setOf_mul_exp_mem_rhoCoverRegularSet (x : R.rhoCover 𝔥 P) :
    IsOpen {Z : R.cartanZeroLieAlgebra 𝔥 |
      x * rhoCoverExpOfRoots hR h𝔥 hP Z ∈ R.rhoCoverRegularSet 𝔥 P} := by
  have : {Z : R.cartanZeroLieAlgebra 𝔥 |
      x * rhoCoverExpOfRoots hR h𝔥 hP Z ∈ R.rhoCoverRegularSet 𝔥 P} =
      ⋂ β ∈ P, {Z | ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) *
        Complex.exp (β (R.cartanZeroToCartan 𝔥 Z)) ≠ 1} := by
    ext Z
    simp only [Set.mem_ofPred_eq, mem_iInter, rhoCoverRegularSet]
    exact forall₂_congr fun β hβ => by rw [cartanRootCharacter_mul_exp hR h𝔥 hP x (hP β hβ)]
  rw [this]
  refine isOpen_biInter_finset fun β _ => isOpen_ne_fun ?_ continuous_const
  exact continuous_const.mul (Complex.continuous_exp.comp
    (β.continuous_of_finiteDimensional.comp
      (R.cartanZeroToCartan 𝔥).continuous_of_finiteDimensional))

/-- **One-sided limits** of `∂(u) F` along `t ↦ x exp~(tT)` at the ends of an interval of
regular points, when `F` agrees on the regular points with a function `E` smooth on `H̃''`
whose derivative `∂(T) ∂(u) E` is bounded on `H̃''`. -/
theorem exists_tendsto_rhoCoverIteratedDerivative (F E : R.rhoCover 𝔥 P → ℂ)
    (x : R.rhoCover 𝔥 P) (T : R.cartanZeroLieAlgebra 𝔥)
    (word : List (R.cartanZeroLieAlgebra 𝔥))
    (hE : R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) E)
    (hEF : ∀ y ∈ R.rhoCoverRegularSet 𝔥 P, E y = F y) {M : ℝ}
    (hM : ∀ y ∈ R.rhoCoverImaginaryRegularSet 𝔥 P,
      ‖R.rhoCoverIteratedDerivative 𝔥 P (T :: word) E y‖ ≤ M)
    {a b : ℝ} (hab : a < b)
    (hreg : ∀ t ∈ Ioo a b,
      x * rhoCoverExpOfRoots hR h𝔥 hP (t • T) ∈ R.rhoCoverRegularSet 𝔥 P) :
    (∃ L, Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P (R.rhoCoverIteratedDerivative 𝔥 P word F)
        (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T))) (𝓝[Ioo a b] a) (𝓝 L)) ∧
    (∃ L, Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P (R.rhoCoverIteratedDerivative 𝔥 P word F)
        (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T))) (𝓝[Ioo a b] b) (𝓝 L)) := by
  set ex := rhoCoverExpOfRoots hR h𝔥 hP with hex
  set S : Set (R.cartanZeroLieAlgebra 𝔥) := {Z | x * ex Z ∈ R.rhoCoverRegularSet 𝔥 P}
  have hS : IsOpen S := isOpen_setOf_mul_exp_mem_rhoCoverRegularSet hR h𝔥 hP x
  set φF : R.cartanZeroLieAlgebra 𝔥 → ℂ := fun Z => F (x * ex Z)
  set φE : R.cartanZeroLieAlgebra 𝔥 → ℂ := fun Z => E (x * ex Z)
  have himag : ∀ y ∈ R.rhoCoverRegularSet 𝔥 P, y ∈ R.rhoCoverImaginaryRegularSet 𝔥 P :=
    fun y hy β hβ _ => hy β hβ
  have hgerm : ∀ Z ∈ S, φF =ᶠ[𝓝 Z] φE := by
    intro Z hZ
    filter_upwards [hS.mem_nhds hZ] with Z' hZ'
    exact (hEF _ hZ').symm
  have hsmooth : ContDiffOn ℝ ∞ φE S := by
    intro Z hZ
    have h1 := hE (x * ex Z) (himag _ hZ)
    have h2 : (fun Y : R.cartanZeroLieAlgebra 𝔥 => R.rhoCoverExtend 𝔥 P E
        (R.rhoCoverCurve 𝔥 P ((x * ex Z : R.rhoCover 𝔥 P) : R.cartanSubgroup 𝔥 × ℂˣ) Y)) =
        fun Y => φE (Z + Y) := by
      funext Y
      rw [rhoCoverExtend_rhoCoverCurve_eq_mul_expOfRoots hR h𝔥 hP, mul_assoc, ← rhoCoverExpOfRoots_add]
    rw [h2] at h1
    have h3 : ContDiffAt ℝ ∞ (fun Y => φE (Z + Y)) (Z - Z) := by rwa [sub_self]
    have h4 := h3.comp (f := fun Z' => Z' - Z) Z (contDiffAt_id.sub contDiffAt_const)
    have h5 : ((fun Y => φE (Z + Y)) ∘ fun Z' => Z' - Z) = φE := by
      funext Z'
      simp
    rw [h5] at h4
    exact h4.contDiffWithinAt
  set ψ := wordLineDeriv word φE
  have hψ : ContDiffOn ℝ ∞ ψ S := contDiffOn_wordLineDeriv hS hsmooth word
  have hg : ∀ t ∈ Ioo a b, R.rhoCoverExtend 𝔥 P (R.rhoCoverIteratedDerivative 𝔥 P word F)
      (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T)) = ψ (t • T) := by
    intro t ht
    rw [rhoCoverExtend_rhoCoverCurve_eq_mul_expOfRoots hR h𝔥 hP, rhoCoverIteratedDerivative_mul_exp hR h𝔥 hP]
    exact (wordLineDeriv_congr (hgerm _ (hreg t ht)) word).eq_of_nhds
  have hderiv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun t : ℝ => ψ (t • T)) (fderiv ℝ ψ (t • T) T) t := by
    intro t ht
    have hd : DifferentiableAt ℝ ψ (t • T) :=
      (hψ.differentiableOn (by simp)).differentiableAt (hS.mem_nhds (hreg t ht))
    have hl : HasDerivAt (fun s : ℝ => s • T) T t := by
      simpa using (hasDerivAt_id t).smul_const T
    exact hd.hasFDerivAt.comp_hasDerivAt t hl
  have hbound : ∀ t ∈ Ioo a b, ‖fderiv ℝ ψ (t • T) T‖ ≤ M := by
    intro t ht
    have hd : DifferentiableAt ℝ ψ (t • T) :=
      (hψ.differentiableOn (by simp)).differentiableAt (hS.mem_nhds (hreg t ht))
    rw [← wordLineDeriv_cons_eq_fderiv hd, ← rhoCoverIteratedDerivative_mul_exp hR h𝔥 hP]
    exact hM _ (himag _ (hreg t ht))
  obtain ⟨⟨L₁, h₁⟩, ⟨L₂, h₂⟩⟩ := exists_tendsto_of_hasDerivAt_Ioo hab hderiv hbound
  have heq : ∀ c : ℝ, (fun t : ℝ => ψ (t • T)) =ᶠ[𝓝[Ioo a b] c]
      fun t : ℝ => R.rhoCoverExtend 𝔥 P (R.rhoCoverIteratedDerivative 𝔥 P word F)
        (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T)) := by
    intro c
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hg t ht).symm
  exact ⟨⟨L₁, h₁.congr' (heq a)⟩, ⟨L₂, h₂.congr' (heq b)⟩⟩

/-- **The curve `t ↦ x exp~(tT)` near the wall of one imaginary root.** If `ξ_α(x) = 1` for an
imaginary root `α` with `Im α(T) = 1`, and `ξ_β(x) ≠ 1` for every other `β ∈ P` except `−α`,
then `x exp~(tT)` is regular for `0 < |t| < δ`. -/
theorem exists_mul_exp_mem_rhoCoverRegularSet (x : R.rhoCover 𝔥 P) {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (T : R.cartanZeroLieAlgebra 𝔥)
    (hT : (α (R.cartanZeroToCartan 𝔥 T)).im = 1)
    (hxα : ((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) = 1)
    (hxβ : ∀ β ∈ P, β ≠ α → β ≠ -α →
      ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1) :
    ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ →
      x * rhoCoverExpOfRoots hR h𝔥 hP (t • T) ∈ R.rhoCoverRegularSet 𝔥 P := by
  have hαT : α (R.cartanZeroToCartan 𝔥 T) = Complex.I :=
    Complex.ext (by simpa using hα.2 _) (by simpa using hT)
  have hxneg : ((R.cartanRootCharacter 𝔥 (-α) (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) = 1 := by
    rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan h𝔥), Units.val_inv_eq_inv_val,
      hxα, inv_one]
  have hother : ∀ᶠ t : ℝ in 𝓝 0, ∀ β ∈ P, β ≠ α → β ≠ -α →
      ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) *
        Complex.exp (β (R.cartanZeroToCartan 𝔥 (t • T))) ≠ 1 := by
    rw [Finset.eventually_all]
    intro β hβ
    by_cases hb : β ≠ α ∧ β ≠ -α
    · have hc : Continuous fun t : ℝ =>
          ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) *
            Complex.exp (β (R.cartanZeroToCartan 𝔥 (t • T))) := by
        simp only [map_smul, Complex.real_smul]
        fun_prop
      have h0 : ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) *
          Complex.exp (β (R.cartanZeroToCartan 𝔥 ((0 : ℝ) • T))) ≠ 1 := by
        simpa using hxβ β hβ hb.1 hb.2
      filter_upwards [hc.continuousAt.eventually (isOpen_ne.mem_nhds h0)] with t ht _ _
      exact ht
    · filter_upwards with t h1 h2
      exact absurd ⟨h1, h2⟩ hb
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| < 2 * Real.pi := by
    have : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi) :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    filter_upwards [this] with t ht
    exact abs_lt.2 ht
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hother.and hsmall)
  refine ⟨δ, hδ, fun t ht0 htδ => ?_⟩
  obtain ⟨hot, hpi⟩ := hδ' (y := t) (by simpa [Real.dist_eq] using htδ)
  intro β hβ
  rw [cartanRootCharacter_mul_exp hR h𝔥 hP x (hP β hβ)]
  by_cases h1 : β = α
  · subst h1
    rw [hxα, one_mul]
    simp only [map_smul, hαT, Complex.real_smul]
    exact exp_mul_I_ne_one ht0 hpi
  by_cases h2 : β = -α
  · subst h2
    rw [hxneg, one_mul]
    simp only [map_smul, LinearMap.neg_apply, hαT, Complex.real_smul]
    rw [mul_neg, ← neg_mul, ← Complex.ofReal_neg]
    exact exp_mul_I_ne_one (neg_ne_zero.2 ht0) (by rwa [abs_neg])
  exact hot β hβ h1 h2

/-- **One-sided limits at a point of the wall of one imaginary root.** -/
theorem exists_tendsto_rhoCoverIteratedDerivative_of_wall (F E : R.rhoCover 𝔥 P → ℂ)
    (x : R.rhoCover 𝔥 P) {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot 𝔥 α)
    (T : R.cartanZeroLieAlgebra 𝔥) (hT : (α (R.cartanZeroToCartan 𝔥 T)).im = 1)
    (hxα : ((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) = 1)
    (hxβ : ∀ β ∈ P, β ≠ α → β ≠ -α →
      ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1)
    (word : List (R.cartanZeroLieAlgebra 𝔥))
    (hE : R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) E)
    (hEF : ∀ y ∈ R.rhoCoverRegularSet 𝔥 P, E y = F y)
    (hM : ∃ M : ℝ, ∀ y ∈ R.rhoCoverImaginaryRegularSet 𝔥 P,
      ‖R.rhoCoverIteratedDerivative 𝔥 P (T :: word) E y‖ ≤ M) :
    ∃ L₁ L₂ : ℂ,
      Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P (R.rhoCoverIteratedDerivative 𝔥 P word F)
          (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T))) (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P (R.rhoCoverIteratedDerivative 𝔥 P word F)
          (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T))) (𝓝[<] 0) (𝓝 L₂) := by
  obtain ⟨δ, hδ, hreg⟩ := exists_mul_exp_mem_rhoCoverRegularSet hR h𝔥 hP x hα T hT hxα hxβ
  obtain ⟨M, hM⟩ := hM
  have hpos := exists_tendsto_rhoCoverIteratedDerivative hR h𝔥 hP F E x T word hE hEF hM hδ
    fun t ht => hreg t ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2)
  have hneg := exists_tendsto_rhoCoverIteratedDerivative hR h𝔥 hP F E x T word hE hEF hM
    (neg_lt_zero.2 hδ) fun t ht => hreg t ht.2.ne (by rw [abs_of_neg ht.2]; linarith [ht.1])
  obtain ⟨L₁, hL₁⟩ := hpos.1
  obtain ⟨L₂, hL₂⟩ := hneg.2
  rw [nhdsWithin_Ioo_eq_nhdsGT hδ] at hL₁
  rw [nhdsWithin_Ioo_eq_nhdsLT (neg_lt_zero.2 hδ)] at hL₂
  exact ⟨L₁, L₂, hL₁, hL₂⟩

end Cover

/-- A finite Schwartz seminorm of weight `0` bounds the derivative pointwise. -/
theorem exists_norm_le_of_rhoCoverSchwartzSeminorm_lt_top {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    {U : Set (R.rhoCover 𝔥 P)} {word : List (R.cartanZeroLieAlgebra 𝔥)}
    {E : R.rhoCover 𝔥 P → ℂ} (h : R.rhoCoverSchwartzSeminorm 𝔥 P U word 0 E < ⊤) :
    ∃ M : ℝ, ∀ y ∈ U, ‖R.rhoCoverIteratedDerivative 𝔥 P word E y‖ ≤ M := by
  refine ⟨(R.rhoCoverSchwartzSeminorm 𝔥 P U word 0 E).toReal, fun y hy => ?_⟩
  have h1 : ENNReal.ofReal ((1 + R.cartanLength
      ((((y : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G))) ^ (0 : ℝ) *
        ‖R.rhoCoverIteratedDerivative 𝔥 P word E y‖) ≤
      R.rhoCoverSchwartzSeminorm 𝔥 P U word 0 E :=
    le_iSup₂ (f := fun (z : R.rhoCover 𝔥 P) (_ : z ∈ U) => ENNReal.ofReal ((1 + R.cartanLength
      ((((z : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G))) ^ (0 : ℝ) *
        ‖R.rhoCoverIteratedDerivative 𝔥 P word E z‖)) y hy
  rwa [Real.rpow_zero, one_mul, ENNReal.ofReal_le_iff_le_toReal h.ne] at h1

/-- Every Schwartz seminorm of a Schwartz function is finite, also for negative weights. -/
theorem schwartzDerivativeSeminorm_lt_top {d : R.IwasawaCoordinates} {f : R.zeroGroup → ℂ}
    (hf : R.schwartzSpace d f) (left right : List R.zeroGroupLieAlgebra) (r : ℝ) :
    schwartzDerivativeSeminorm d left right r f < ⊤ :=
  lt_of_le_of_lt (HarishChandraSchwartz.nu_mono (fun _ => R.cartanLength_nonneg _)
    (le_max_left r 0) _) (hf.2 left right _ (le_max_right r 0))

end RealReductiveGroup

end Langlands.RealReductive
