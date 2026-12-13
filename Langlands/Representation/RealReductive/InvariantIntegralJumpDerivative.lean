import Langlands.Representation.RealReductive.InvariantIntegralJumpCompact
import Langlands.Representation.RealReductive.RhoCoverExponentialDerivatives

/-! # Linearity of derivatives and convergence for transformed words -/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Langlands.RealReductive.Jump
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan H)
  {P : Finset (H →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem H P)

local notation "E" => R.cartanZeroLieAlgebra H
local notation "E'" => R.cartanZeroLieAlgebra H'
local notation "C" => R.rhoCover H P

local notation "U" => R.rhoCoverImaginaryRegularSet H P
local notation "Sm" => R.IsRhoCoverSmoothOn H P U
local notation "D" => R.rhoCoverDerivative H P
local notation "W" => R.rhoCoverIteratedDerivative H P

include hR hh hP

theorem smoothD {F : C → ℂ} (hF : Sm F) (z : E) : Sm (D z F) := by
  intro x hx
  have h := hF x hx
  simp only [rhoCoverExtend_rhoCoverCurve hR hh hP, rhoCoverDerivative_mul_rhoCoverExp hR hh hP] at h ⊢
  apply ((h.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := z))).congr_of_eventuallyEq
  filter_upwards [(h.of_le (m := 1) (by simp)).eventually (by simp)] with p hp
  exact (hp.differentiableAt (by simp)).lineDeriv_eq_fderiv

theorem smoothAdd {F B : C → ℂ} (hF : Sm F) (hB : Sm B) (b : ℂ) : Sm (F + b • B) := by
  intro x hx
  have h := hF x hx
  have k := hB x hx
  simp only [rhoCoverExtend_rhoCoverCurve hR hh hP, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h k ⊢
  exact h.add (contDiffAt_const.mul k)

private theorem smoothW (w : List E) {F : C → ℂ} (hF : Sm F) : Sm (W w F) := by
  induction w with
  | nil => exact hF
  | cons z w ih => exact smoothD hR hh hP ih z

private theorem curveDiff {F : C → ℂ} (hF : Sm F) (z : E) {x : C} (hx : x ∈ U) :
    HasDerivAt (fun t : ℝ => F (x * R.rhoCoverExp hR hh hP (t • z))) (D z F x) 0 := by
  have h := hF x hx
  simp only [rhoCoverExtend_rhoCoverCurve hR hh hP, rhoCoverDerivative] at h ⊢
  apply DifferentiableAt.hasDerivAt
  have hd := (h.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt z
  simp only [HasLineDerivAt, zero_add] at hd
  exact hd.differentiableAt

theorem wordAdd (w : List E) {F B : C → ℂ} (hF : Sm F) (hB : Sm B) (b : ℂ)
    {x : C} (hx : x ∈ U) : W w (F + b • B) x = W w F x + b * W w B x := by
  induction w generalizing x with
  | nil => rfl
  | cons z w ih =>
    have he : ∀ᶠ t : ℝ in 𝓝 0, x * R.rhoCoverExp hR hh hP (t • z) ∈ U := by
      have ho : IsOpen U := by
        classical
        unfold rhoCoverImaginaryRegularSet
        simp only [Set.ofPred_forall]
        apply isOpen_biInter_finset
        intro α _
        apply isOpen_iInter_of_finite
        intro _
        have hξ : Continuous (fun y : C => (R.cartanRootCharacter H α y.val.1 : ℂ)) :=
          Units.continuous_val.comp ((R.continuous_cartanRootCharacter H α).comp
            (continuous_fst.comp continuous_subtype_val))
        exact (isClosed_eq hξ continuous_const).isOpen_compl
      have hc : Continuous (fun t : ℝ => x * R.rhoCoverExp hR hh hP (t • z)) :=
        continuous_const.mul ((R.continuous_rhoCoverExp hR hh hP).comp
          (continuous_id.smul continuous_const))
      exact hc.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa [rhoCoverExp_zero]))
    have hd := (curveDiff hR hh hP (smoothW hR hh hP w hF) z hx).add
      ((curveDiff hR hh hP (smoothW hR hh hP w hB) z hx).const_mul b)
    change D z (W w (F + b • B)) x = _
    rw [rhoCoverDerivative]
    simp only [rhoCoverExtend_rhoCoverCurve hR hh hP]
    apply HasDerivAt.deriv
    apply hd.congr_of_eventuallyEq
    filter_upwards [he] with t ht
    exact ih ht

theorem wordSub (w : List E) {F B : C → ℂ} (hF : Sm F) (hB : Sm B)
    {x : C} (hx : x ∈ U) : W w (F - B) x = W w F x - W w B x := by
  simpa [sub_eq_add_neg] using wordAdd hR hh hP w hF hB (-1) hx

theorem regularEq (w : List E) {F B : C → ℂ}
    (he : ∀ x ∈ R.rhoCoverRegularSet H P, F x = B x) :
    Set.EqOn (W w F) (W w B) (R.rhoCoverRegularSet H P) := by
  induction w with
  | nil => exact fun x hx => he x hx
  | cons z w ih => exact rhoCoverDerivative_congr hR hh hP isOpen_rhoCoverRegularSet z ih


variable (V : R.cartanZeroLieAlgebra H) (a : R.cartanZeroLieAlgebra H' →ₗ[ℝ] ℝ)
  (κ : R.cartanZeroLieAlgebra H' →ₗ[ℝ] R.cartanZeroLieAlgebra H)

private theorem smoothTwist (w : List E') {F : C → ℂ} (hF : Sm F) :
    Sm (w.foldr (twist V a κ) F) := by
  induction w with
  | nil => exact hF
  | cons z w ih => exact smoothAdd hR hh hP (smoothD hR hh hP ih _) (smoothD hR hh hP ih _) _

theorem tendstoTwist (x : C) (hx : x ∈ U) {F : C → ℂ} {B : ℕ → C → ℂ}
    (hF : Sm F) (hB : ∀ i, Sm (B i))
    (h : ∀ w : List E, Tendsto (fun i => W w (B i) x) atTop (𝓝 (W w F x)))
    (w : List E') (l : List E) :
    Tendsto (fun i => W l (w.foldr (twist V a κ) (B i)) x) atTop
      (𝓝 (W l (w.foldr (twist V a κ) F) x)) := by
  induction w generalizing l with
  | nil => exact h l
  | cons z w ih =>
    have he (A : C → ℂ) (ha : Sm A) :
        W l ((z :: w).foldr (twist V a κ) A) x =
          W (l ++ [κ z]) (w.foldr (twist V a κ) A) x +
          Complex.I * a z * W (l ++ [V]) (w.foldr (twist V a κ) A) x := by
      have hs := smoothTwist hR hh hP V a κ w ha
      simp only [rhoCoverIteratedDerivative,
        List.foldr_append, List.foldr_cons, List.foldr_nil]
      exact wordAdd hR hh hP l (smoothD hR hh hP hs (κ z)) (smoothD hR hh hP hs V) _ hx
    simp only [he F hF, fun i => he (B i) (hB i)]
    exact (ih _).add ((ih _).const_mul _)

end Langlands.RealReductive.Jump
