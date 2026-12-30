import Langlands.Stabilization.Local.WeightedPadic.RationalChambers
import Langlands.Stabilization.Local.WeightedPadic.SchemeParabolic

/-! # Height coordinates and scheme parabolics for rational chambers -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]

/-- A realization of invariant character heights in a Levi flat of a root system. -/
structure ChamberFrame (L : SourceLevi X M) (R : Finset B) (a : Submodule ℝ B) where
  roots : IsRootSet R
  flat : IsLeviSpace R a
  project : (rationalCharacters M.G →+ ℝ) →ₗ[ℝ] a
  pair : Weighted.FixedCharacter M.α → a →ₗ[ℝ] ℝ
  evaluate : ∀ χ x, pair χ (project x) = x χ.val
  separates : ∀ x y, (∀ χ, pair χ x = pair χ y) → x = y
  spans : Submodule.span ℝ (Set.range fun m : rationalPoints M.G =>
    project (localHeight M.G m).toAdd) = ⊤
  relative : ∀ m : rationalPoints M.G,
    (project (localHeight M.G m).toAdd).val ∈ relativeSpace R a ↔
      (Weighted.twistedHeight X.α).height (L.L.chart.i m) = 0

variable {L : SourceLevi X M} {R : Finset B} {a : Submodule ℝ B}

/-- The full height of a Levi element, including the central component. -/
def ChamberFrame.height (D : ChamberFrame L R a) (m : rationalPoints M.G) : a :=
  D.project (localHeight M.G m).toAdd

/-- Scheme parabolics, their realization by central directions and an adapted compact subgroup.
The last condition compares the two Levi factors across a wall inside the compact subgroup. -/
structure ChamberSystem (D : ChamberFrame L R a) where
  base : ↥(parabolics R a)
  P : ↥(parabolics R a) → SchemeParabolic X M (L.L.levi ≫ L.L.incl) L.L.z
  baseRadical : (P base).points = L.L.chart.U
  distinct : Function.Injective fun S => (P S).points
  covers : ∀ J : LeviCoordinates X.α M.α, J.chart.i = L.L.chart.i →
    J.chart.j = L.L.chart.j → ∃ S, ∃ e : (P S).P ≅ J.P, e.hom ≫ J.incl = (P S).incl
  chambers : ∀ S : ↥(parabolics R a), ∃ m ∈ Subgroup.center (rationalPoints M.G),
    rationalPoints.mapEquiv M.α m = m ∧
      IsRegular R a (D.height m).val ∧ posSet R (D.height m).val = S.val
  contracts : ∀ m ∈ Subgroup.center (rationalPoints M.G), rationalPoints.mapEquiv M.α m = m →
    IsRegular R a (D.height m).val → ∀ S : ↥(parabolics R a), posSet R (D.height m).val = S.val →
      ∀ u, u ∈ (P S).points ↔
        Tendsto (fun n : ℕ => (L.L.chart.i m)⁻¹ ^ n * u * (L.L.chart.i m) ^ n) atTop (𝓝 1)
  K : Subgroup (rationalPoints X.G)
  compact : IsCompact (K : Set (rationalPoints X.G))
  isOpen : IsOpen (K : Set (rationalPoints X.G))
  maximal : ∀ H : Subgroup (rationalPoints X.G), IsCompact (H : Set (rationalPoints X.G)) →
    K ≤ H → H ≤ K
  factor : ∀ S g, ∃ (m : rationalPoints M.G) (u : (P S).points) (k : K),
    g = L.L.chart.i m * u.val * k.val
  positive : ∀ (S T : ↥(parabolics R a)) (v : a), IsAdjacentAlong R a S.val T.val v →
    ∀ (u : (P S).points) (m : rationalPoints M.G) (w : (P T).points),
      u.val * L.L.chart.i m * w.val ∈ K → ∃ r : ℝ, 0 ≤ r ∧ D.height m = r • v

#check ChamberFrame
#check ChamberSystem

end Langlands.Stabilization.Local.WeightedPadic
