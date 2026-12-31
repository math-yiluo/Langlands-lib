import Langlands.Stabilization.Local.WeightedPadic.ParabolicTransport
import Langlands.Stabilization.Local.WeightedPadic.DescentFromBlocks
import Langlands.Representation.Hecke.TestFunction

/-! # Simultaneous changes of base for relative traces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open TraceFormula.Ordinary.WeightedCharacter
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

/-- On one common regular set, changes to any base preserve every relative
trace of the compressed test. The level is prescribed. -/
def FaceGalleryStatement : Prop :=
  BlockRegularityStatement.{u,v,r} → AdjacentTransportStatement.{u,v,r} →
  ChangeParabolicStatement.{u,v,r} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a),
    FullLattice Λ → AdmissibleCharacter X → ∀ (τ : TemperedOmega.{u} M)
      (N : OpenSubgroup (rationalPoints X.G)) (f : SchwartzBruhat (rationalPoints X.G)),
    N.toSubgroup ≤ C.baseChart.L.chart.K → f ∈ Hecke.TestFunction.biInvariant N.toSubgroup N.toSubgroup →
    ∃ S : Set (RealTorus Λ), IsOpen S ∧ Dense S ∧ ∀ s ∈ S,
      ∃ A : C.Compression τ s f, A.level = N ∧ s ∈ A.S ∧
        ∀ T : ↥(parabolics R a), ∃ (L' : SourceLevi X M) (C' : RationalChambers L' e R a),
          C'.A.base = T ∧ C'.A.parabolic = C.A.parabolic ∧ C'.realize = C.realize ∧
          ∃ A' : C'.Compression τ s f, A'.level = N ∧ s ∈ A'.S ∧
            ∀ Q ∈ faces R a, faceWeight R a A.raw Q = faceWeight R a A'.raw Q

#check FaceGalleryStatement

end Langlands.Stabilization.Local.WeightedPadic
