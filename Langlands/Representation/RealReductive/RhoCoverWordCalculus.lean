import Langlands.Representation.RealReductive.CartanCoefficientSum
import Langlands.Representation.RealReductive.EllipticRhoCoverExpansion
import Langlands.Representation.RealReductive.CartanDirectionalLimit
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Word derivatives in lifted Cartan exponential coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup
open Filter Set
open scoped ContDiff _root_.Topology
universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)}

local notation "V" => R.cartanZeroLieAlgebra h
local notation "T" => R.rhoCover h P
local notation "D" => R.rhoCoverIteratedDerivative h P

variable (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
  (hP : R.IsCartanPositiveSystem h P)

/-- The lifted exponential based at `x` as a map into the cover. -/
def rhoCoverParam (x : T) (Y : V) : T := x * R.rhoCoverExp hR hh hP Y

local notation "p" => rhoCoverParam hR hh hP

theorem rhoCoverParam_zero (x : T) : p x 0 = x := by
  have he := R.rhoCoverExp_add hR hh hP 0 0
  rw [zero_add] at he
  exact (congrArg (x * ·) (show R.rhoCoverExp hR hh hP 0 = 1 from
    mul_left_cancel (he.symm.trans (mul_one _).symm))).trans (mul_one _)

theorem continuous_rhoCoverParam (x : T) : Continuous (p x) :=
  continuous_const.mul (R.continuous_rhoCoverExp hR hh hP)

theorem rhoCoverParam_add (x : T) (Y Z : V) : p x (Y + Z) = p (p x Y) Z := by
  simp only [rhoCoverParam, R.rhoCoverExp_add hR hh hP, mul_assoc]

theorem rhoCoverExtend_curve_eq (F : T → ℂ) (x : T) (Y : V) :
    R.rhoCoverExtend h P F (R.rhoCoverCurve h P x.val Y) = F (p x Y) :=
  rhoCoverExtend_eq F (p x Y) rfl

variable {U : Set (R.rhoCover h P)} {F H : R.rhoCover h P → ℂ}

include hR hh hP in
theorem isRhoCoverSmoothOn_iff_param : R.IsRhoCoverSmoothOn h P U F ↔
    ∀ x ∈ U, ContDiffAt ℝ ∞ (F ∘ p x) (0 : V) := by
  simp only [IsRhoCoverSmoothOn, rhoCoverExtend_curve_eq hR hh hP, Function.comp_def]

theorem contDiffOn_rhoCoverParam (hf : R.IsRhoCoverSmoothOn h P U F) (x : T) :
    ContDiffOn ℝ ∞ (F ∘ p x) (p x ⁻¹' U) := by
  intro Y hY
  have hg := (isRhoCoverSmoothOn_iff_param hR hh hP).mp hf (p x Y) hY
  have ht : ContDiffAt ℝ ∞ (fun Z : V => Z - Y) Y := contDiffAt_id.sub contDiffAt_const
  have hg' : ContDiffAt ℝ ∞ (F ∘ p (p x Y)) (Y - Y) := by simpa only [sub_self] using hg
  have hc := (hg'.comp (f := fun Z : V => Z - Y) Y ht).contDiffWithinAt (s := p x ⁻¹' U)
  have he (Z : V) : Y + (Z - Y) = Z := by abel
  simpa only [Function.comp_def, ← rhoCoverParam_add, he] using hc

theorem rhoCoverDerivative_param (x : T) (Y Z : V) (hf : DifferentiableAt ℝ (F ∘ p x) Z) :
    R.rhoCoverDerivative h P Y F (p x Z) = fderiv ℝ (F ∘ p x) Z Y := by
  rw [← hf.lineDeriv_eq_fderiv]
  simp only [rhoCoverDerivative, rhoCoverExtend_curve_eq hR hh hP, lineDeriv,
    Function.comp_def, rhoCoverParam_add]

theorem contDiffOn_rhoCoverWord (hU : IsOpen U) (hf : R.IsRhoCoverSmoothOn h P U F)
    (x : T) (w : List V) : ContDiffOn ℝ ∞ (D w F ∘ p x) (p x ⁻¹' U) := by
  have ho := hU.preimage (continuous_rhoCoverParam hR hh hP x)
  induction w with
  | nil => exact contDiffOn_rhoCoverParam hR hh hP hf x
  | cons Y w ih =>
    have hd := (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp ih
    apply (hd.2.clm_apply (contDiffOn_const (c := Y))).congr
    intro Z hZ
    exact rhoCoverDerivative_param hR hh hP x Y Z
      ((hd.1 Z hZ).differentiableAt (ho.mem_nhds hZ))

include hR hh hP in
theorem rhoCoverWord_congr (hU : IsOpen U) (he : EqOn F H U) (w : List V) :
    EqOn (D w F) (D w H) U := by
  induction w with
  | nil => exact he
  | cons Y w ih =>
    intro x hx
    change R.rhoCoverDerivative h P Y (D w F) x = R.rhoCoverDerivative h P Y (D w H) x
    simp only [rhoCoverDerivative, rhoCoverExtend_curve_eq hR hh hP]
    apply EventuallyEq.deriv_eq
    have hc : Continuous (fun t : ℝ => p x (t • Y)) :=
      (continuous_rhoCoverParam hR hh hP x).comp (continuous_id.smul continuous_const)
    exact ((hc.tendsto' 0 x (by rw [zero_smul, rhoCoverParam_zero])).eventually
      (hU.mem_nhds hx)).mono fun _ ht => ih ht

include hR hh hP in
theorem rhoCoverWord_sub (hU : IsOpen U) (hf : R.IsRhoCoverSmoothOn h P U F)
    (hg : R.IsRhoCoverSmoothOn h P U H) (w : List V) :
    EqOn (D w (F - H)) (D w F - D w H) U := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons Y w ih =>
    intro x hx
    have ho := hU.preimage (continuous_rhoCoverParam hR hh hP x)
    have h0 : (0 : V) ∈ p x ⁻¹' U := by rwa [mem_preimage, rhoCoverParam_zero]
    have hd {B : T → ℂ} (hb : R.IsRhoCoverSmoothOn h P U B) :=
      ((contDiffOn_rhoCoverWord hR hh hP hU hb x w).contDiffAt
        (ho.mem_nhds h0)).differentiableAt (by simp)
    have hi := rhoCoverWord_congr hR hh hP hU ih [Y] hx
    change R.rhoCoverDerivative h P Y (D w (F - H)) x =
      R.rhoCoverDerivative h P Y (D w F - D w H) x at hi
    refine hi.trans ?_
    change _ = R.rhoCoverDerivative h P Y (D w F) x - R.rhoCoverDerivative h P Y (D w H) x
    have hs : DifferentiableAt ℝ ((D w F - D w H) ∘ p x) 0 := (hd hf).sub (hd hg)
    have eq {B : T → ℂ} (hb : DifferentiableAt ℝ (B ∘ p x) 0) :
        R.rhoCoverDerivative h P Y B x = fderiv ℝ (B ∘ p x) 0 Y := by
      simpa only [rhoCoverParam_zero] using rhoCoverDerivative_param hR hh hP x Y 0 hb
    rw [eq hs, eq (hd hf), eq (hd hg)]
    exact DFunLike.congr_fun (fderiv_sub (hd hf) (hd hg)) Y

include hR hh hP in
/-- Uniformly Cauchy sequences for all word derivatives on an open set have
smooth limits there, with uniform convergence for each derivative. -/
theorem exists_rhoCoverSmooth_limit (hU : IsOpen U) {a : ℕ → T → ℂ}
    (ha : ∀ j, R.IsRhoCoverSmoothOn h P U (a j))
    (hc : ∀ w, UniformCauchySeqOn (fun j => D w (a j)) atTop U) :
    ∃ B, R.IsRhoCoverSmoothOn h P U B ∧
      ∀ w, TendstoUniformlyOn (fun j => D w (a j)) (D w B) atTop U := by
  have hlim (w : List V) (x : T) (hx : x ∈ U) :=
    cauchySeq_tendsto_of_complete ((hc w).cauchySeq hx)
  choose! g hg using hlim
  have hu (w : List V) := (hc w).tendstoUniformlyOn_of_tendsto (hg w)
  have hs (x : T) := by
    have ho := hU.preimage (continuous_rhoCoverParam hR hh hP x)
    have hd (j : ℕ) (w : List V) (Z : V) (hZ : Z ∈ p x ⁻¹' U) :=
      ((contDiffOn_rhoCoverWord hR hh hP hU (ha j) x w).contDiffAt
        (ho.mem_nhds hZ)).differentiableAt (by simp)
    exact smooth_word_limits_of_uniform (f := fun j w => D w (a j) ∘ p x)
      (g := fun w => g w ∘ p x) ho hd
      (fun j w Z hZ Y => (rhoCoverDerivative_param hR hh hP x Y Z (hd j w Z hZ)).symm)
      (fun w => (hu w).comp (p x))
  have hs0 (w : List V) (x : T) (hx : x ∈ U) : ContDiffAt ℝ ∞ (g w ∘ p x) 0 :=
    ((hs x).1 w).contDiffAt ((hU.preimage (continuous_rhoCoverParam hR hh hP x)).mem_nhds
      (by rwa [mem_preimage, rhoCoverParam_zero]))
  refine ⟨g [], (isRhoCoverSmoothOn_iff_param hR hh hP).mpr (hs0 []), fun w =>
    (hu w).congr_right ?_⟩
  induction w with
  | nil => exact fun _ _ => rfl
  | cons Y w ih =>
    intro x hx
    refine Eq.trans ?_ (rhoCoverWord_congr hR hh hP hU ih [Y] hx)
    have h0 : (0 : V) ∈ p x ⁻¹' U := by rwa [mem_preimage, rhoCoverParam_zero]
    have he := (rhoCoverDerivative_param hR hh hP x Y 0
      ((hs0 w x hx).differentiableAt (by simp))).trans ((hs x).2 w 0 h0 Y)
    simp only [Function.comp_apply, rhoCoverParam_zero] at he
    exact he.symm

end Langlands.RealReductive.RealReductiveGroup
