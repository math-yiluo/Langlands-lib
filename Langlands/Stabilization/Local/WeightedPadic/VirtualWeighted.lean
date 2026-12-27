import Langlands.Stabilization.Local.WeightedPadic.RationalWeightedCharacter
import Langlands.Stabilization.Local.WeightedPadic.TraceOrbits

/-! # Weighted characters on virtual tempered traces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

/-- Descent of weighted characters to virtual twisted traces, with one Levi
level for all test functions of a given ambient level. -/
def VirtualWeightedStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a),
    FullLattice Λ → AdmissibleCharacter X → AdmissibleCharacter M →
    ∀ J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J →
      (∃! w : traceSpan.{u} M e →ₗ[ℂ] Distribution (rationalPoints X.G),
        ∀ τ s, w (traceVector e τ s) = J τ s) ∧
      ∀ w : traceSpan.{u} M e →ₗ[ℂ] Distribution (rationalPoints X.G),
        (∀ τ s, w (traceVector e τ s) = J τ s) →
        ∀ K : CompactOpenSubgroup (rationalPoints X.G),
          ∃ H : CompactOpenSubgroup (rationalPoints M.G),
            ∀ f : SchwartzBruhat (rationalPoints X.G), IsBiInvariant K.toSubgroup f →
              ∀ x ∈ withoutFixed e H, w x f = 0

end Langlands.Stabilization.Local.WeightedPadic
