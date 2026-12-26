import Langlands.Stabilization.Local.Weighted.CorrectionProduct
import Langlands.Stabilization.Local.Weighted.ModifiedDescent

/-! # Prime splitting and the pointwise modified weight expansion -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open Endoscopy.Weighted GMFamily QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

/-- Splitting at zero, the corrected sum of bare weights, and the comparison
of modified and Arthur weights on the centralizer quotient. -/
def CorrectionProductLaws : Prop :=
  ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    (∀ c d, IsFamily R a c → IsFamily R a d →
      familyZeroValue R a (familyMul a c d) =
        ∑ S ∈ faces R a, familyZeroValue (leviRoots R S) a (fun P => c (S ∪ P)) *
          comparisonPrime R a d S) ∧
    (∀ (σ : a → a) (b : a → ℝ) (v : Finset E → StrongDual ℝ a → ℂ)
      (weights : leviSpaces R a → ℂ),
      (∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ r : ℝ, σ α = r • α) →
      IsFamily R a v → PrimeWeights R a v weights →
      ∑ L : leviSpaces R a, leviCorrection R a L.val (correctionFamily a σ b) * weights L =
        familyZeroValue R a (familyMul a (correctionFamily a σ b) v)) ∧
    (∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F]
      {G M : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
      [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
      {θ : G ≅ G} {τ : M ≅ M} [MeasurableSpace E] [BorelSpace E]
      {T : Type} [Fintype T] (X : ArthurData θ τ R a T)
      {p : rationalPoints M} (J : X.A.Jordan p) (Q : ArthurCorrection J R a)
      (C : PointCentralizer τ p) {dg : Measure (rationalPoints G)}
      (m : OrbitMeasure dg (X.stabilizer C)) (ω : rationalPoints G →* ℂˣ)
      (ρ : E → E) (B : ∀ S, PerturbationFace X J C m ω S),
      let σ := projectedRho a Q.roots ρ
      let σ₀ := projectedRho a (indivisibleRoots Q.roots) (fun β => Q.rho β • Q.coroot β)
      (∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ r : ℝ, σ α = r • α) →
      (∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ r : ℝ, σ₀ α = r • α) →
      (∀ S : faces R a, ∀ α ∈ restrictedRoots a (leviRoots R S.val), α ≠ 0 →
        let D := (B S).correction
        projectedRho a (indivisibleRoots D.roots) (fun β => D.rho β • D.coroot β) α = σ₀ α) →
      (∀ q, ∃ v, IsFamily R a v ∧
        PrimeWeights R a v (fun L => (X.quotientWeight C L q : ℂ)) ∧
        ∀ S : faces R a, PrimeWeights (leviRoots R S.val) a (fun P => v (S.val ∪ P))
          (fun K => (B S).weight K q)) →
      ∀ t, FaceExpansion Q ρ B t)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.CorrectionProductLaws
