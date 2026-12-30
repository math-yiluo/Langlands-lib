import Langlands.Stabilization.Local.WeightedPadic.VirtualWeighted

/-! # A criterion for descent of weighted traces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

namespace TemperedOmega

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (e : Weighted.HeightImage M.α ≃+ Λ)

/-- The actual representation of the Levi at the imaginary parameter. -/
abbrev atParameter (τ : TemperedOmega.{u} M) (s : RealTorus Λ) :=
  Langlands.twist (heightCharacter (heightCoordinates (Weighted.twistedHeight M.α) e 0).linear s)
    τ.π.representation

end TemperedOmega

/-- Compatibility on the compact picture with ordinary intertwiners between
any two imaginary twists of the inducing representations. -/
def RationalChambers.WeightNaturality {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) : Prop :=
  ∀ (τ σ : TemperedOmega.{u} M) W W', C.IsWeight τ W → C.IsWeight σ W' →
    ∀ (s t : RealTorus Λ) (f : (σ.atParameter e t).IntertwiningMap (τ.atParameter e s))
      (v : C.Space σ) (w : C.Space τ),
      (∀ k ∈ C.baseChart.L.chart.K, w.val k = f (v.val k)) →
      ∀ k ∈ C.baseChart.L.chart.K, (W s w).val k = f ((W' t v).val k)

/-- Naturality suffices for the extension. The level bound holds for every
extension satisfying the prescribed generator values. -/
def VirtualWeightedReductionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a),
    FullLattice Λ → AdmissibleCharacter X → AdmissibleCharacter M →
    ∀ J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J →
      (C.WeightNaturality.{u} → ∃! w : traceSpan.{u} M e →ₗ[ℂ] Distribution (rationalPoints X.G),
        ∀ τ s, w (traceVector e τ s) = J τ s) ∧
      ∀ w : traceSpan.{u} M e →ₗ[ℂ] Distribution (rationalPoints X.G),
        (∀ τ s, w (traceVector e τ s) = J τ s) →
        ∀ K : CompactOpenSubgroup (rationalPoints X.G),
          ∃ H : CompactOpenSubgroup (rationalPoints M.G),
            ∀ f : SchwartzBruhat (rationalPoints X.G), IsBiInvariant K.toSubgroup f →
              ∀ x ∈ withoutFixed e H, w x f = 0

end Langlands.Stabilization.Local.WeightedPadic
