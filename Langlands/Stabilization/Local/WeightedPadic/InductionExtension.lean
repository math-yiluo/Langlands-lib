import Langlands.Stabilization.Local.WeightedPadic.TraceImageDescent

/-! # Induction maps on reducible twisted traces -/

open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

/-- A linear induction map specified on ordinary irreducible pairs already has
its prescribed values on all finite-length tempered pairs. -/
def InductionExtensionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F},
    AdmissibleCharacter M → AdmissibleCharacter N →
    ∀ (Q : SourceLevi M N) (I : Dist N →ₗ[ℂ] Dist M), IsInduction.{u} Q I →
    ∀ {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
      (d : Weighted.HeightImage N.α ≃+ Γ), FullLattice Γ →
    ∀ (τ : TemperedOmega.{u} N) R P, SameRestriction Q d τ R → Induces Q d τ R P →
      ∀ s, I (τ.traceAt d s) = inducingTrace (M := M) P s

#check InductionExtensionStatement

end Langlands.Stabilization.Local.WeightedPadic.TraceImage
