import Langlands.Representation.RealReductive.InvariantIntegralPositiveSystemTransfer
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanZeroCoverParameter
import Langlands.Representation.RealReductive.CartanZeroRoots
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Analysis.DirectionalDerivativeWord

/-!
# Exponential charts of the ρ-cover and roots on `𝔥 ∩ ⁰𝔤`

For a θ-stable Cartan subalgebra `𝔥` of a group with connected real points, a positive system
`P` and a point `x₀` of the ρ-cover `H̃`, the map `Y ↦ x₀ · exp~ Y` from `V = 𝔥 ∩ ⁰𝔤` is the
exponential chart of `H̃` at `x₀`. This module records how the calculus of `H̃` reads in these
charts and two facts about roots restricted to `V`.

* `rhoCoverIteratedDerivative_mul_rhoCoverExp`: `∂(u) G (x₀ · exp~ Y₀)` is the iterated
  directional derivative along the word `u` of `Y ↦ G (x₀ · exp~ Y)` at `Y₀`.
* `contDiffAt_mul_rhoCoverExp`, `isRhoCoverSmoothOn_iff`: smoothness on a subset of `H̃` is
  smoothness of the charts.
* `cartanRootCharacter_mul_rhoCoverExp`: `ξ_α(x₀ · exp~ Y) = ξ_α(x₀) e^{α(Y)}`.
* `cartanRoot_apply_eq_cartanZero`: a root is determined by its values on `V`, since it vanishes
  on the centre of `𝔤`.
* `eq_or_eq_neg_of_forall_im_eq_zero`: if a root `β` vanishes on `V` wherever the imaginary
  root `α` does, then `β = ±α`. Such `β = cα` with `c ∈ ℂ`; on the compact part of `𝔥` both
  roots take imaginary values, so `c` is real, and the root system is reduced.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct ContDiff Topology
open Filter

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-! ### Roots on `𝔥 ∩ ⁰𝔤` -/

section Roots

/-- A root is determined by its values on `𝔥 ∩ ⁰𝔤`: it vanishes on the split part of the
centre of `𝔤`. -/
theorem cartanRoot_apply_eq_cartanZero (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) (X : 𝔥) :
    α X = α (R.cartanZeroToCartan 𝔥 (R.zeroCartanToCartanZeroLieAlgebra
      (connectedRealPointsInnerType 𝔸 G R hR) 𝔥
        (R.zeroCartanProjection (connectedRealPointsInnerType 𝔸 G R hR) hh.1 X))) := by
  let hI := connectedRealPointsInnerType 𝔸 G R hR
  have he := LinearMap.congr_fun (R.cartanRoot_eq_comp_zeroCartanProjection hI hh.1 hα) X
  rw [R.cartanZeroToCartan_zeroCartanToCartanZeroLieAlgebra]
  exact he

/-- A root does not vanish on `𝔥 ∩ ⁰𝔤`. -/
theorem exists_apply_cartanZeroToCartan_ne_zero (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) :
    ∃ Y : R.cartanZeroLieAlgebra 𝔥, α (R.cartanZeroToCartan 𝔥 Y) ≠ 0 := by
  by_contra! hv
  apply hα.1
  ext X
  rw [cartanRoot_apply_eq_cartanZero hR hh hα X]
  exact hv _

/-- A root that is a complex multiple of an imaginary root is `±` that root. -/
theorem eq_or_eq_neg_of_forall_eq_mul (hh : R.IsThetaStableCartan 𝔥) {α β : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (hβ : R.IsCartanRoot 𝔥 β) {c : ℂ}
    (h : ∀ X, β X = c * α X) : β = α ∨ β = -α := by
  obtain ⟨Y, hY⟩ : ∃ Y, α Y ≠ 0 := by
    by_contra! h0
    exact hα.1.1 (LinearMap.ext h0)
  obtain ⟨K, A, hK, hA, rfl⟩ := exists_cartan_compact_add_split hh Y
  have hαA : α A = 0 :=
    Complex.ext (hα.2 A) (cartanRoot_im_eq_zero_of_mem_pSpace hh hα.1 A hA)
  have hαK : α K ≠ 0 := by rwa [map_add, hαA, add_zero] at hY
  have hreK := hα.2 K
  have hβK := cartanRoot_re_eq_zero_of_mem_realKAlgebra hh hβ K hK
  rw [h K] at hβK
  have him : (α K).im ≠ 0 := fun h0 => hαK (Complex.ext hreK h0)
  have hc : c.im = 0 := by
    simp only [Complex.mul_re, hreK, mul_zero, zero_sub, neg_eq_zero] at hβK
    exact (mul_eq_zero.1 hβK).resolve_right him
  have hβ' : β = c.re • α := by
    ext X
    rw [h X, LinearMap.smul_apply, Complex.real_smul]
    congr 1
    exact Complex.ext rfl (by simp [hc])
  exact R.hasReducedCartanRoots hh hα.1 hβ hβ'

/-- **Non-proportionality.** If a root `β` vanishes at the points of `𝔥 ∩ ⁰𝔤` where the
imaginary root `α` does, then `β = ±α`. -/
theorem eq_or_eq_neg_of_forall_im_eq_zero (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {α β : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot 𝔥 α)
    (hβ : R.IsCartanRoot 𝔥 β)
    (h : ∀ Y : R.cartanZeroLieAlgebra 𝔥, (α (R.cartanZeroToCartan 𝔥 Y)).im = 0 →
      β (R.cartanZeroToCartan 𝔥 Y) = 0) :
    β = α ∨ β = -α := by
  set ι := R.cartanZeroToCartan 𝔥 with hι
  obtain ⟨Y₀, hY₀⟩ := exists_apply_cartanZeroToCartan_ne_zero hR hh hα.1
  have hre : ∀ Y, (α (ι Y)).re = 0 := fun Y => hα.2 _
  set t := (α (ι Y₀)).im with ht
  have ht0 : t ≠ 0 := fun h0 => hY₀ (Complex.ext (hre _) h0)
  have hβY : ∀ Y, β (ι Y) = ((α (ι Y)).im / t : ℝ) * β (ι Y₀) := by
    intro Y
    have hk := h (Y - ((α (ι Y)).im / t) • Y₀) (by
      rw [map_sub, map_smul, map_sub, map_smul, Complex.sub_im, Complex.smul_im, ← ht]
      rw [smul_eq_mul, div_mul_cancel₀ _ ht0, sub_self])
    rw [map_sub, map_smul, map_sub, map_smul, sub_eq_zero, Complex.real_smul] at hk
    exact hk
  have hαY : ∀ Y, α (ι Y) = Complex.I * ((α (ι Y)).im : ℂ) := fun Y => by
    apply Complex.ext <;> simp [hre]
  refine eq_or_eq_neg_of_forall_eq_mul hh hα hβ (c := β (ι Y₀) / (Complex.I * t)) fun X => ?_
  rw [cartanRoot_apply_eq_cartanZero hR hh hβ X, cartanRoot_apply_eq_cartanZero hR hh hα.1 X,
    hβY]
  conv_rhs => rw [hαY]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have ht0' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
  push_cast
  field_simp

end Roots

/-! ### Exponential charts -/

section Charts

variable (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan 𝔥)
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)

include hR hh hP in
theorem rhoCoverExp_zero : R.rhoCoverExp hR hh hP 0 = 1 := by
  have he := R.rhoCoverExp_add hR hh hP 0 0
  rw [zero_add] at he
  exact mul_left_cancel (he.symm.trans (mul_one _).symm)

include hR hh hP in
theorem mul_rhoCoverExp_add (x : R.rhoCover 𝔥 P) (Y Z : R.cartanZeroLieAlgebra 𝔥) :
    x * R.rhoCoverExp hR hh hP (Y + Z) =
      x * R.rhoCoverExp hR hh hP Y * R.rhoCoverExp hR hh hP Z := by
  rw [R.rhoCoverExp_add, mul_assoc]

include hR hh hP in
/-- The root characters in an exponential chart: `ξ_α(x · exp~ Y) = ξ_α(x) e^{α(Y)}`. -/
theorem cartanRootCharacter_mul_rhoCoverExp {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α)
    (x : R.rhoCover 𝔥 P) (Y : R.cartanZeroLieAlgebra 𝔥) :
    ((R.cartanRootCharacter 𝔥 α ((x * R.rhoCoverExp hR hh hP Y : R.rhoCover 𝔥 P) :
        R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) =
      ((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) *
        Complex.exp (α (R.cartanZeroToCartan 𝔥 Y)) := by
  rw [show ((x * R.rhoCoverExp hR hh hP Y : R.rhoCover 𝔥 P) : R.cartanSubgroup 𝔥 × ℂˣ).1 =
      (x : R.cartanSubgroup 𝔥 × ℂˣ).1 * R.cartanZeroExpToSubgroup hR hh.1 Y from rfl,
    map_mul, Units.val_mul, R.cartanRootCharacter_cartanZeroExp hR hh hα Y]

include hR hh hP in
/-- One derivative in an exponential chart. -/
theorem rhoCoverDerivative_mul_rhoCoverExp (F : R.rhoCover 𝔥 P → ℂ) (x : R.rhoCover 𝔥 P)
    (Y Y₀ : R.cartanZeroLieAlgebra 𝔥) :
    R.rhoCoverDerivative 𝔥 P Y F (x * R.rhoCoverExp hR hh hP Y₀) =
      deriv (fun t : ℝ => F (x * R.rhoCoverExp hR hh hP (Y₀ + t • Y))) 0 := by
  unfold rhoCoverDerivative
  simp only [rhoCoverExtend_rhoCoverCurve hR hh hP, mul_rhoCoverExp_add hR hh hP]

include hR hh hP in
/-- **Iterated derivatives in an exponential chart**: `∂(u) F (x · exp~ Y₀)` is the iterated
directional derivative along `u` of `Y ↦ F (x · exp~ Y)` at `Y₀`. -/
theorem rhoCoverIteratedDerivative_mul_rhoCoverExp (F : R.rhoCover 𝔥 P → ℂ)
    (x : R.rhoCover 𝔥 P) (word : List (R.cartanZeroLieAlgebra 𝔥))
    (Y₀ : R.cartanZeroLieAlgebra 𝔥) :
    R.rhoCoverIteratedDerivative 𝔥 P word F (x * R.rhoCoverExp hR hh hP Y₀) =
      Langlands.Analysis.lineDerivWord word (fun Y => F (x * R.rhoCoverExp hR hh hP Y)) Y₀ := by
  induction word generalizing Y₀ with
  | nil => rfl
  | cons Y word ih =>
    change R.rhoCoverDerivative 𝔥 P Y (R.rhoCoverIteratedDerivative 𝔥 P word F)
      (x * R.rhoCoverExp hR hh hP Y₀) = _
    rw [rhoCoverDerivative_mul_rhoCoverExp hR hh hP, Langlands.Analysis.lineDerivWord_cons]
    simp only [ih]

include hR hh hP in
/-- Smoothness at the points of `U` gives smooth charts. -/
theorem contDiffAt_mul_rhoCoverExp {U : Set (R.rhoCover 𝔥 P)} {F : R.rhoCover 𝔥 P → ℂ}
    (hF : R.IsRhoCoverSmoothOn 𝔥 P U F) (x : R.rhoCover 𝔥 P) {Y₀ : R.cartanZeroLieAlgebra 𝔥}
    (hY₀ : x * R.rhoCoverExp hR hh hP Y₀ ∈ U) :
    ContDiffAt ℝ ∞ (fun Y => F (x * R.rhoCoverExp hR hh hP Y)) Y₀ := by
  have h1 := hF _ hY₀
  simp only [rhoCoverExtend_rhoCoverCurve hR hh hP] at h1
  have heq : (fun Y => F (x * R.rhoCoverExp hR hh hP Y)) =
      (fun Y => F (x * R.rhoCoverExp hR hh hP Y₀ * R.rhoCoverExp hR hh hP Y)) ∘
        (fun Y => Y - Y₀) := by
    funext Y
    simp only [Function.comp_apply, ← mul_rhoCoverExp_add hR hh hP, add_sub_cancel]
  rw [heq]
  exact ContDiffAt.comp Y₀ (by simpa using h1) (contDiffAt_id.sub contDiffAt_const)

include hR hh hP in
/-- Smoothness on a subset of the ρ-cover is smoothness of the exponential charts at its
points. -/
theorem isRhoCoverSmoothOn_iff {U : Set (R.rhoCover 𝔥 P)} {F : R.rhoCover 𝔥 P → ℂ} :
    R.IsRhoCoverSmoothOn 𝔥 P U F ↔
      ∀ x ∈ U, ContDiffAt ℝ ∞ (fun Y => F (x * R.rhoCoverExp hR hh hP Y)) 0 := by
  simp only [IsRhoCoverSmoothOn, rhoCoverExtend_rhoCoverCurve hR hh hP]

end Charts

end Langlands.RealReductive.RealReductiveGroup
