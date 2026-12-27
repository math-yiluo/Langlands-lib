import Langlands.Endoscopy.GeometricTransfer.ArchChamber

/-! # Symmetry and realization of one homogeneous term on an elliptic chart -/

noncomputable section
open Filter Set Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open RayJet
universe u v w

/-- Along a line a homogeneous term contributes exactly one Taylor coefficient. -/
theorem RayJet.coeff_power (a : ℂ) (n m : ℕ) :
    coeff (fun t : ℝ => t ^ n • a) m = if m = n then a else 0 := by
  rw [coeff, iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_fun_pow_zero]
  split
  · subst m
    exact inv_smul_smul₀ (by exact_mod_cast n.factorial_ne_zero) a
  · rw [Nat.cast_zero, zero_smul, smul_zero]

namespace ArchOrbital
variable {A : ArchOrbital.{u,v,w}}

/-- An identity on regular rows passes to the Taylor coefficients of the rays. -/
theorem Ray.read_multiple (R T : A.Ray) (x : A.Q) (a : ℂ)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), A.tests.eval (R.point t) x = a * A.tests.eval (T.point t) x)
    (n : ℕ) : R.read n x = a * T.read n x := by
  refine (coeff_congr (R.smooth x) ((T.smooth x).const_smul a) ?_ n).trans ?_
  · filter_upwards [R.evaluates x, T.evaluates x, h] with t hr ht he
    rw [hr, ht, he, smul_eq_mul]
  · change coeff (fun t => a • T.extend x t) n = a • coeff (T.extend x) n
    simp only [coeff, iteratedDeriv_fun_const_smul (contDiffAt_infty.mp (T.smooth x) n)]
    exact smul_comm _ _ _

theorem Ray.read_power (R : A.Ray) (x : A.Q) (a : ℂ) (n : ℕ)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), A.tests.eval (R.point t) x = t ^ n • a)
    (m : ℕ) : R.read m x = if m = n then a else 0 := by
  refine (coeff_congr (R.smooth x) (g := fun t => t ^ n • a) (by fun_prop) ?_ m).trans
    (coeff_power a n m)
  filter_upwards [R.evaluates x, h] with t hr he
  exact hr.trans he

namespace Chamber
variable {D : Type} (charts : D → A.Chamber)

/-- One reference chamber and the directions in the atlas to which its expansion
contributes. A zero weight excludes a direction. `translate` places every Weyl
translate of a reference direction in the atlas with the regular character law. -/
structure EllipticPiece where
  base : A.Chamber
  W : Type
  [group : Group W]
  [finite : Finite W]
  act : W →* (base.E ≃L[ℝ] base.E)
  χ : W →* ℂ
  coord : ∀ d, (charts d).Ω → base.E
  weight : ∀ d, (charts d).Ω → ℂ
  translate : ∀ g : W, ∀ v : base.Ω, ∃ d, ∃ z : (charts d).Ω,
    weight d z ≠ 0 ∧ coord d z = act g v.val ∧ ∀ x : A.Q, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      A.tests.eval ((charts d).point z t) x =
        weight d z * χ g * A.tests.eval (base.point v t) x

namespace EllipticPiece
variable {charts} (B : EllipticPiece charts)

/-- The normalized expansions agree across the chambers of this piece. -/
def Common (x : A.Q) : Prop :=
  ∀ d z, B.weight d z ≠ 0 → ∀ n, ((charts d).ray z).read n x =
    B.weight d z * homogeneous (B.base.extend x) n (B.coord d z)

def Transforms (p : B.base.E → ℂ) : Prop :=
  ∀ (g : B.W) v, p (B.act g v) = B.χ g * p v

theorem transforms {x : A.Q} (hx : B.Common x) (n : ℕ) :
    B.Transforms (homogeneous (B.base.extend x) n) := by
  intro g
  let p := homogeneous (B.base.extend x) n
  have ha := homogeneous_analytic (B.base.extend x) n
  have h₁ : AnalyticOnNhd ℝ (fun v => p (B.act g v)) univ :=
    fun v _ => (ha _ (mem_univ _)).comp ((B.act g).toContinuousLinearMap.analyticAt v)
  have h₂ : AnalyticOnNhd ℝ (fun v => B.χ g * p v) univ :=
    fun v _ => analyticAt_const.mul (ha v (mem_univ _))
  obtain ⟨v, hv⟩ := B.base.nonempty
  suffices (fun v => p (B.act g v)) = (fun v => B.χ g * p v) from congrFun this
  apply h₁.eq_of_eventuallyEq h₂ (z₀ := v)
  filter_upwards [B.base.openSet.mem_nhds hv] with u hu
  obtain ⟨d, z, hw, he, ht⟩ := B.translate g ⟨u, hu⟩
  have h := ((charts d).ray z).read_multiple (B.base.ray ⟨u, hu⟩) x
    (B.weight d z * B.χ g) (ht x) n
  rw [hx d z hw, he, B.base.read_ray, mul_assoc] at h
  exact mul_left_cancel₀ hw h

/-- The geometric input is a test realizing one equivariant polynomial in this
piece, with zero values along the remaining directions for small positive radii. -/
def PolynomialLifts (C : Submodule ℂ A.Q) : Prop :=
  ∀ (n : ℕ) (L : (B.base.E [×n]→L[ℝ] ℂ)), B.Transforms (fun v => L (fun _ => v)) →
    ∃ y ∈ C, ∀ d z, ∀ᶠ t in 𝓝[>] (0 : ℝ), A.tests.eval ((charts d).point z t) y =
      t ^ n • (B.weight d z * L (fun _ => B.coord d z))

theorem realize_degree {C : Submodule ℂ A.Q} (lift : B.PolynomialLifts C)
    {x : A.Q} (hx : B.Common x) (n : ℕ) :
    ∃ y ∈ C, ∀ d z m, ((charts d).ray z).read m y =
      if m = n then B.weight d z * homogeneous (B.base.extend x) n (B.coord d z) else 0 := by
  let L := (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n (B.base.extend x) 0
  obtain ⟨y, hy, he⟩ := lift n L (B.transforms hx n)
  exact ⟨y, hy, fun d z m => ((charts d).ray z).read_power y _ n (he d z) m⟩

end EllipticPiece
end Chamber
end ArchOrbital
end Langlands.Endoscopy.GeometricTransfer
