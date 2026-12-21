import Langlands.Endoscopy.Real.ProductRealFrame
import Langlands.Representation.RealReductive.EllipticRhoCoverExpansion

/-! # Genuine characters constructed from signed plane coordinates -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape}

namespace Frame

variable (F : Frame R 𝔥 P s) (k : s.I → ℕ) (p : Position s) (flip : Orthogonal s → Bool)

/-- The base character of differential `λ - ρ`. -/
def base : R.cartanSubgroup 𝔥 →* ℂˣ :=
  (∏ i : Orthogonal s, (if flip i then (F.coord (p i))⁻¹ else F.coord (p i)) ^ (k i.val / 2)) /
    ∏ j : Index s, F.coord j ^ (j.val + s.NO % 2)

theorem base_apply (b : R.cartanSubgroup 𝔥) :
    F.base k p flip b = (∏ i : Orthogonal s,
      (if flip i then (F.coord (p i) b)⁻¹ else F.coord (p i) b) ^ (k i.val / 2)) /
      ∏ j : Index s, F.coord j b ^ (j.val + s.NO % 2) := by
  simp only [base, MonoidHom.div_apply, MonoidHom.finsetProd_apply, MonoidHom.pow_apply]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by split <;> rfl

theorem continuous_base : Continuous (F.base k p flip) := by
  simp_rw [show (⇑(F.base k p flip)) = _ from funext (F.base_apply k p flip)]
  refine Continuous.div' (continuous_finsetProd _ fun i _ => ?_)
    (continuous_finsetProd _ fun j _ => (F.continuous j).pow _)
  split <;> first | exact (F.continuous _).inv.pow _ | exact (F.continuous _).pow _

/-- Multiplying the base character by the tautological cover coordinate
restores the half sum to the differential. -/
def lift : R.rhoCover 𝔥 P →* ℂˣ := R.rhoCoverCharacter 𝔥 P (F.base k p flip)

theorem genuine : R.IsGenuineRhoCoverCharacter 𝔥 P (F.lift k p flip) :=
  isGenuineRhoCoverCharacter_rhoCoverCharacter P (F.continuous_base k p flip)

theorem base_exp (Y : R.cartanZeroLieAlgebra 𝔥) (b : R.cartanSubgroup 𝔥)
    (hb : (b : R.zeroGroup) = R.cartanZeroExp 𝔥 Y) :
    (F.base k p flip b : ℂ) = Complex.exp
      ((F.parameter k p flip - R.rhoFunctional 𝔥 P) (R.cartanZeroToCartan 𝔥 Y)) := by
  rw [LinearMap.sub_apply, parameter_apply, F.rho, Complex.exp_sub, Complex.exp_sum,
    Complex.exp_sum, base_apply, Units.val_div_eq_div_val, Units.coe_prod, Units.coe_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.val_pow_eq_pow_val, Complex.exp_nat_mul]
    split
    · rw [Units.val_inv_eq_inv_val, F.exponential _ Y b hb, Complex.exp_neg]
    · rw [F.exponential _ Y b hb]
  · exact Finset.prod_congr rfl fun j _ => by
      rw [Units.val_pow_eq_pow_val, Complex.exp_nat_mul, F.exponential _ Y b hb]

theorem differential (hh : R.IsThetaStableCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P) :
    R.IsRhoCoverDifferential 𝔥 P (F.lift k p flip) (F.parameter k p flip) :=
  isRhoCoverDifferential_rhoCoverCharacter hh (fun _ hα => R.finrank_cartanRootSpace_eq_one hh hα)
    hP (F.base_exp k p flip)

/-- On a scalar of order dividing two the value is independent of all
orientations and positions, including away from the Cartan identity component. -/
theorem central (hc : R.IsConnectedRealPoints) {D : RealData.{w} s} {x : RealSum}
    (hx : Discrete D x k) (a : D.Z →* ℂˣ) (ha : a ^ 2 = 1) (t : D.Z)
    (z : R.cartanCentralSubgroup 𝔥) (hz : ∀ j, F.coord j z.val = a t) :
    rhoCoverCentralCharacter hc (F.lift k p flip) z = scalarCentre s a x t := by
  have hi : (a t)⁻¹ = a t := inv_eq_of_mul_eq_one_right (by
    rw [← sq, ← MonoidHom.pow_apply, ha, MonoidHom.one_apply])
  change 1 * F.base k p flip z.val = _
  rw [one_mul, base_apply, scalarCentre, hx.scalarHalf_eq]
  simp only [hz, hi, ite_self, Finset.prod_pow_eq_pow_sum, MonoidHom.div_apply,
    MonoidHom.pow_apply, Shape.rhoSum]

/-- A seed from the coordinate construction, given regularity and the
Weyl stabilizer condition. -/
def seed (hh : R.IsThetaStableCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hr : R.IsRegularParameter 𝔥 (F.parameter k p flip))
    (hn : ¬ R.HasNegativeRhoCoverWeylStabilizer 𝔥 P (F.lift k p flip)) : EllipticSeed R 𝔥 P where
  η := F.lift k p flip
  lam := F.parameter k p flip
  genuine := F.genuine k p flip
  differential := F.differential k p flip hh hP
  regular := hr
  stabilizer := hn

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
