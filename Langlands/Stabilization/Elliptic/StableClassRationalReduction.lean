import Langlands.Stabilization.Elliptic.StableClassRationalSteps

/-! # Reduction of the rationality of strongly regular Galois-stable classes

Proof of `StronglyRegularStableClassRationalReductionStatement`. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- The lift of a Galois-stable class to the coset of the derived group through a rational
point `t` of a Borel torus, followed by the rationality inside that coset, gives the rational
point `t · n` in the class. -/
theorem stronglyRegularStableClassRationalReduction :
    StronglyRegularStableClassRationalReductionStatement := by
  intro hLift hCoset F _ _ G hG hsc a y hy hstable
  obtain ⟨B, i, T, j, hi, hij, t, x, hyx⟩ := hLift hG hsc a y hstable
  obtain ⟨n, g, hg⟩ := hCoset hG hsc a i j hi hij t x y hy hstable hyx
  exact ⟨rationalPoints.map j t * rationalPoints.map a.derivedInclusion n, g, hg⟩

end Langlands.Stabilization.Elliptic
