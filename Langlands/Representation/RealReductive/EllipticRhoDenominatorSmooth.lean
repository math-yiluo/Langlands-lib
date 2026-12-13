import Langlands.Representation.RealReductive.CartanCoverExponential
import Langlands.Representation.RealReductive.EllipticCartanRoots

/-! # Smoothness of the signed Weyl denominator on an elliptic Cartan -/

set_option autoImplicit false

open scoped ContDiff

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)}

/-- An elliptic Cartan has no real roots, so the real-root sign is everywhere one. -/
theorem realRootSign_eq_one_of_isEllipticCartan (hh : R.IsEllipticCartan h)
    (P : Finset (h →ₗ[ℝ] ℂ)) (t : R.cartanSubgroup h) : R.realRootSign h P t = 1 := by
  classical
  have hempty : P.filter (R.IsRealCartanRoot h) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun α _ hα => hα.1.1 ?_
    ext Y
    exact Complex.ext ((isImaginaryCartanRoot_of_isEllipticCartan hh hα.1).2 Y) (hα.2 Y)
  simp [realRootSign, hempty]

/-- The signed denominator is smooth in lifted exponential coordinates even where
some of its factors vanish. -/
theorem contDiffAt_sign_mul_weylDenominator (hR : R.IsConnectedRealPoints)
    (hh : R.IsEllipticCartan h) (hP : R.IsCartanPositiveSystem h P) (x : R.rhoCover h P) :
    ContDiffAt ℝ ∞ (fun Y =>
      let z := x * rhoCoverExpOfRoots hR hh.1 (fun _ hα => hP.isCartanRoot hα) Y
      (R.realRootSign h P z.val.1 : ℂ) * R.weylDenominator h P z) 0 := by
  simp only [realRootSign_eq_one_of_isEllipticCartan hh, Complex.ofReal_one, one_mul,
    weylDenominator, Subgroup.coe_mul, Prod.snd_mul, Prod.fst_mul, Units.val_mul]
  have hs (α : h →ₗ[ℝ] ℂ) : ContDiff ℝ ∞ (fun Y => Complex.exp (α (R.cartanZeroToCartan h Y))) :=
    (α.comp (R.cartanZeroToCartan h)).toContinuousLinearMap.contDiff.cexp
  apply ContDiff.contDiffAt
  refine (contDiff_const.mul (hs (R.rhoFunctional h P))).mul (contDiff_prod fun α hα => ?_)
  refine contDiff_const.sub ?_
  simp only [rhoCoverExpOfRoots, map_mul, Units.val_inv_eq_inv_val, Units.val_mul,
    R.cartanRootCharacter_cartanZeroExp hR hh.1 (hP.isCartanRoot hα)]
  exact (contDiff_const.mul (hs α)).inv fun Y =>
    mul_ne_zero (Units.ne_zero _) (Complex.exp_ne_zero _)

end Langlands.RealReductive.RealReductiveGroup
