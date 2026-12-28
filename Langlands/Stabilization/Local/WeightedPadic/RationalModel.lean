import Langlands.Stabilization.Local.WeightedPadic.OrbitSeries

/-! # Spectral input on the span of rational tempered traces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage M.α ≃+ Λ}

/-- Use the actual trace span for virtual classes and the given inducing orbits. -/
abbrev RationalModel (X : SourceSpace F) (O : TraceOrbits.{u} e) :=
  TemperedModel.{0,v,0,0,0,_,0,0} (latticeOrbits M e) (rationalPoints X.G)
    (TemperedOmega.{u} M) O.T (traceSpan.{u} M e)

/-- Identification of every component of the model on generators or on representatives. -/
def IsRationalModel (O : TraceOrbits.{u} e) (J : RationalFamily.{u} X M Λ)
    (P : RationalModel X O) : Prop :=
  (∀ τ, P.rep τ = traceVector e τ 0) ∧
  (∀ s τ t, P.twist s (traceVector e τ t) = traceVector e τ (t + s)) ∧
  P.orbit = O.orbit ∧ (∀ H, P.noFixed H = (withoutFixed e H : Set _)) ∧
  (∀ x f, P.tr x ((latticeOrbits M e).compact.classOf f) = x.val f) ∧
  ∀ τ s, P.J (traceVector e τ s) = J τ s

/-- The model on rational points satisfies all hypotheses for spectral localization. -/
def RationalModelStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {b : Submodule ℝ B} (C : RationalChambers L e R b)
    (O : TraceOrbits.{u} e),
    FullLattice Λ → AdmissibleCharacter X → AdmissibleCharacter M →
    (∀ j, Nonempty (DescentGeometry C (O.source j).Q (O.source j).d)) →
    ∀ J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J →
      (∃! P, IsRationalModel O J P) ∧
      ∀ P, IsRationalModel O J P → SpectralInput e J P

end Langlands.Stabilization.Local.WeightedPadic
