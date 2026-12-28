import Langlands.Stabilization.Local.WeightedPadic.CentralVanishing

/-! # Changing the inducing parabolic in the rational weighted trace -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

/-- Changing just the base of a system of parabolics preserves the weighted
family and its height characterization of the map on almost compact tests. -/
def ChangeParabolicStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {b : Submodule ℝ B} (C : RationalChambers L e R b),
    FullLattice Λ → UnitaryCharacter X →
    (∀ T : ↥(parabolics R b), ∃ C' : RationalChambers (C.chart T) e R b,
      C'.A.base = T ∧ C'.A.parabolic = C.A.parabolic ∧ C'.realize = C.realize) ∧
    ∀ {L' : SourceLevi X M} (C' : RationalChambers L' e R b),
      C'.A.parabolic = C.A.parabolic → C'.realize = C.realize →
      ∀ J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J →
        C'.IsWeightedFamily J ∧
        (∀ J' : RationalFamily.{u} X M Λ, C'.IsWeightedFamily J' → J' = J) ∧
        ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] Φ,
          IsRationalPhi L e σ J Φ ↔ IsRationalPhi L' e σ J Φ

end Langlands.Stabilization.Local.WeightedPadic
