import Langlands.Stabilization.Local.WeightedPadic.DescentFromBlocks

/-! # Simultaneous relative weights of one composite block -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open TraceFormula.Ordinary.WeightedCharacter
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

/-- With a prescribed sufficiently fine level and arbitrary normalized face data,
one common compression gives the required relative weights on a dense open set. -/
def SimultaneousFacesStatement : Prop :=
  BlockRegularityStatement.{u,w,r} → CentralVanishingStatement.{u,w,r} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M N : SourceSpace F}
    {L : SourceLevi X M} {Q : SourceLevi M N}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
    {e : Weighted.HeightImage M.α ≃+ Λ} {d : Weighted.HeightImage N.α ≃+ Γ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}
    (G : DescentGeometry C Q d), FullLattice Γ → UnitaryCharacter X → AdmissibleCharacter N →
    ∀ f : SchwartzBruhat (rationalPoints X.G),
      ∃ J : OpenSubgroup (rationalPoints X.G), ∀ K : OpenSubgroup (rationalPoints X.G), K ≤ J →
      ∀ (H : G.FaceData.{u} f) (τ : TemperedOmega.{u} N),
      ∃ S : Set (RealTorus Γ), IsOpen S ∧ Dense S ∧ ∀ ν ∈ S,
        ∃ A : G.A.Compression τ ν f, A.level = K ∧ ν ∈ A.S ∧
          ∀ Z, faceWeight R G.a A.raw (G.piece Z).S = H.value τ Z ν

#check SimultaneousFacesStatement

end Langlands.Stabilization.Local.WeightedPadic
