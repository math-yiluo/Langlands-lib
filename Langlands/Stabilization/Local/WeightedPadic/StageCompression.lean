import Langlands.Stabilization.Local.WeightedPadic.DescentFromBlocks
import Langlands.Stabilization.Local.WeightedPadic.TwistedStages

/-! # Restriction of chamber operators in stages -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

/-- On an extension of each chamber the two standard operators agree up to independent
constant Haar scales. The same comparison map is used at every shift. -/
def StageOperators {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
    {L : SourceLevi X M} {Q : SourceLevi M N}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
    {e : Weighted.HeightImage M.α ≃+ Λ} {d : Weighted.HeightImage N.α ≃+ Γ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}
    (G : DescentGeometry C Q d) {τ : TemperedOmega.{u} N} {π : TemperedOmega.{u} M}
    (ν : RealTorus Γ) (W : C.Block π) (V : G.A.Block τ) (i : W.H ≃ₗ[ℂ] V.H) : Prop :=
  ∀ T ∈ parabolics R b, ∃ U ∈ parabolics R G.a, T ⊆ U ∧
    ∃ (j : W.K T →L[ℂ] V.K U) (c c' : ℂ), c ≠ 0 ∧ c' ≠ 0 ∧
      ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ b),
        (∀ x, j (W.J 0 T ℓ x) = c • V.J ν U (extendParam b G.a ℓ) (i x)) ∧
        (∀ y, i (W.opp 0 T ℓ y) = c' • V.opp ν U (extendParam b G.a ℓ) (j y))

/-- Identify the full spaces at a common level by evaluation of the inner section.
The induced compression has conjugate test operator. Matching the standard operators
on chamber extensions then suffices for the induced trace comparison. -/
def StageCompressionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M N : SourceSpace F}
    {L : SourceLevi X M} {Q : SourceLevi M N}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
    {e : Weighted.HeightImage M.α ≃+ Λ} {d : Weighted.HeightImage N.α ≃+ Γ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}
    (G : DescentGeometry C Q d) {τ : TemperedOmega.{u} N} {π : TemperedOmega.{u} M}
    {ν : RealTorus Γ} (m : InnerModel Q d τ ν π),
    FullLattice Λ → FullLattice Γ → AdmissibleCharacter X →
    ∀ {f : SchwartzBruhat (rationalPoints X.G)} (A : G.A.Compression τ ν f)
      (W : C.Block π) S (hW : C.IsWeightBlock π A.level W S),
      ∃ (i : W.H ≃ₗ[ℂ] A.D.H) (U : C.Space π →ₗ[ℂ] W.H)
        (h : ∀ R₀ P, SameRestriction C.baseChart e π R₀ → Induces C.baseChart e π R₀ P →
          (P.integrated X.D.dg 0 f).val = W.incl.comp U),
        (∀ x k, k ∈ C.baseChart.L.chart.K →
          (A.D.incl (i x)).val k = (m.T ((W.incl x).val k)).val 1) ∧
        (∀ x, i (U (W.incl x)) = A.testOp (i x)) ∧
        (ν ∈ A.S → 0 ∈ S → StageOperators G ν W A.D i →
          (RationalChambers.Compression.mk A.level W S hW U h).Compares
            (inducedFamily R b G.a A.raw))

#check StageOperators
#check StageCompressionStatement

end Langlands.Stabilization.Local.WeightedPadic
