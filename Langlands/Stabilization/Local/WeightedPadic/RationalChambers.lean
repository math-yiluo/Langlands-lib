import Langlands.Stabilization.Local.WeightedPadic.RationalHeights
import Langlands.TraceFormula.Local.ArthurWeighted

/-! # Chamber coordinates and imaginary shifts for rational twisted Levi spaces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily TraceFormula.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe v r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (L : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]

/-- The rational chart for each chamber with common maximal compact subgroup.
The base retains the given embedded Levi, twisted origin and radical. -/
structure RationalChambers (R : Finset B) (a : Submodule ℝ B) where
  A : ArthurHeights X.α M.α R a
  measures : ∀ S, SourceRestriction (A.parabolic S) X.D M.D
  inclusions : ∀ S, (A.parabolic S).levi ≫ (A.parabolic S).incl = L.L.levi ≫ L.L.incl
  origins : ∀ S, (A.parabolic S).chart.j = L.L.chart.j
  baseRadical : (A.parabolic A.base).chart.U = L.L.chart.U
  distinct : Function.Injective fun S => (A.parabolic S).chart.U
  realize : E ≃ₗ[ℝ] a
  relative : ∀ x : Λ,
    (realize x.val).val ∈ relativeSpace R a ↔ Weighted.leviHeightLinear L.L (e.symm x) = 0
  agrees : ∀ m : rationalPoints M.G,
    (realize (e ((Weighted.twistedHeight M.α).height m)).val).val -
      (A.project (localHeight M.G m).toAdd).val ∈ centralSpace R
  chambers : ∀ S : ↥(parabolics R a), ∃ m ∈ Subgroup.center (rationalPoints M.G),
    rationalPoints.mapEquiv M.α m = m ∧
    let h := (realize (e ((Weighted.twistedHeight M.α).height m)).val).val
    IsRegular R a h ∧ posSet R h = S.val
  contracts : ∀ m ∈ Subgroup.center (rationalPoints M.G), rationalPoints.mapEquiv M.α m = m →
    let h := (realize (e ((Weighted.twistedHeight M.α).height m)).val).val
    IsRegular R a h → ∀ S : ↥(parabolics R a), posSet R h = S.val →
      ∀ u, u ∈ (A.parabolic S).chart.U ↔
        Tendsto (fun n : ℕ => (L.L.chart.i m)⁻¹ ^ n * u * (L.L.chart.i m) ^ n) atTop (𝓝 1)

namespace RationalChambers

variable {L e} {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a)

def chart (S : ↥(parabolics R a)) : SourceLevi X M := ⟨C.A.parabolic S, C.measures S⟩

/-- The auxiliary imaginary parameter as a character of the full height lattice. -/
def shift (ℓ : StrongDual ℝ a) : RealTorus Λ :=
  QuotientAddGroup.mk (ℓ.toLinearMap.comp C.realize.toLinearMap)

end RationalChambers

/-- Simultaneous realization of the twisted parabolics, with heights compatible
with the given lattice coordinates and with the phase convention of the torus. -/
def RationalChambersStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : Weighted.HeightImage M.α ≃+ Λ), FullLattice Λ →
    (∃ (n : ℕ) (R : Finset (EuclideanSpace ℝ (Fin n))) (a : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      Nonempty (RationalChambers L e R a)) ∧
    ∀ {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
      {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a),
      Continuous C.shift ∧ ∀ (x : Λ) (s : RealTorus Λ) (ℓ : StrongDual ℝ a),
        phase x (s + C.shift ℓ) = phase x s * Complex.exp ((ℓ (C.realize x.val) : ℂ) * Complex.I)

#check RationalChambersStatement

end Langlands.Stabilization.Local.WeightedPadic
