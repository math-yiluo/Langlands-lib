import Langlands.Stabilization.Local.Weighted.ModifiedDescent

/-! # Parabolic descent and the quantitative comparison with Arthur's integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open Endoscopy.Weighted.LogGerm (Torus)
open QuotientIntegration HarmonicAnalysis GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w

/-- From the pointwise weight expansion and Arthur estimates on the normalized
constant terms to MW II.1.5(2), the limit, and II.1.5(3). -/
def ModifiedDescentLaws : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    {T : Type} [Fintype T] (X : ArthurData θ τ R a T)
    {p : rationalPoints M} (J : X.A.Jordan p) (Q : ArthurCorrection J R a)
    (C : PointCentralizer τ p) {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
    (m : OrbitMeasure dg (X.stabilizer C)) (ω : rationalPoints G →* ℂˣ)
    (hω : Continuous (fun g => (ω g : ℂ))) (f : SchwartzBruhat (rationalPoints G))
    (ρ : E → E) (B : ∀ S, PerturbationFace X J C m ω S),
    let U := (restrictedRoots a R).erase 0
    let I := indivisibleRoots U
    let l := 𝓝[offRootWalls R a F X.χ] (1 : Torus F T)
    let d := exponentDifference X J Q ρ
    let c := fun t => correctionFamily a d (perturbationBase a F X.χ t)
    let c₁ := correctionFamily a d (multiplicityBase a F I)
    let W := modifiedSum X J Q C m ω ρ f
    (∀ᶠ t in l, FaceExpansion Q ρ B t ∧
      (∀ L, Integrable (X.density ω C f t L) m.ν) ∧
      ∀ S, (B S).Compatible t ∧ ∀ K, Integrable ((B S).density f t K) m.ν) →
    (∀ᶠ t in l, W t = ∑ S : faces R a,
      comparisonPrime R a (c t) S.val * (B S).sum hω f t) ∧
    ((∀ α ∈ U, X.χ α ≠ 0) →
    IndivisibleSystem Q.roots (indivisibleRoots Q.roots) → HasArthurSums X J Q ρ →
    (∀ α ∈ I, ∀ n : ℕ, 0 < n → n • α ∈ U → X.χ (n • α) = n • X.χ α) →
    ∀ (r : Torus F T → ℝ) (s : ℝ), 0 < s → Tendsto r l (𝓝 0) → (∀ᶠ t in l, 0 ≤ r t) →
    (∀ S : faces R a, ∃ A : ℝ, 0 < A ∧
      ∀ᶠ t in 𝓝[offRootWalls (leviRoots R S.val) a F (B S).D.χ] (1 : Torus F T),
        ‖(B S).integral hω f - (B S).sum hω f t‖ ≤ A * r t ^ s) →
    let y := ∑ S : faces R a, comparisonPrime R a c₁ S.val * (B S).integral hω f
    l.NeBot ∧ Tendsto W l (𝓝 y) ∧ modifiedJ X J Q C m ω ρ f = y ∧
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in l, ‖y - W t‖ ≤ A * r t ^ s)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ModifiedDescentLaws
