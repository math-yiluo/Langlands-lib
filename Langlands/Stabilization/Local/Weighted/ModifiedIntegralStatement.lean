import Langlands.Stabilization.Local.Weighted.ModifiedIntegral

/-! # Comparison with Arthur's family and support of the modified orbital integral -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open Endoscopy.Weighted.LogGerm (Torus)
open QuotientIntegration HarmonicAnalysis GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe u w

def ModifiedIntegralLaws : Prop :=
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
    (C : PointCentralizer τ p) {dg : Measure (rationalPoints G)}
    (m : OrbitMeasure dg (X.stabilizer C)) (ω : rationalPoints G →* ℂˣ),
    let H := twistedHeight θ
    let y := H.height (X.A.point p)
    let U := (restrictedRoots a R).erase 0
    let I := indivisibleRoots U
    let l := 𝓝[offRootWalls R a F X.χ] (1 : Torus F T)
    (∀ α ∈ U, X.χ α ≠ 0) →
    l.NeBot ∧ HasArthurSums X J Q (splitAt X J Q) ∧
    (indivisibleRoots Q.roots = Q.roots →
      ∀ f, modifiedSum X J Q C m ω (splitAt X J Q) f = X.arthurSum J Q C m ω f ∧
        modifiedJ X J Q C m ω (splitAt X J Q) f = X.arthurWeightedJ J Q C m ω f) ∧
    ∀ ρ : E → E,
      let d := exponentDifference X J Q ρ
      let c := fun t => correctionFamily a d (perturbationBase a F X.χ t)
      let c₁ := correctionFamily a d (multiplicityBase a F I)
      let W := modifiedSum X J Q C m ω ρ
      let K := modifiedJ X J Q C m ω ρ
      (∀ t, modifiedFamily X J Q ρ t = familyMul a (c t) (X.arthurFamily Q t)) ∧
      (IndivisibleSystem Q.roots (indivisibleRoots Q.roots) → HasArthurSums X J Q ρ →
        (∀ α ∈ I, ∀ n : ℕ, 0 < n → n • α ∈ U → X.χ (n • α) = n • X.χ α) →
        (∀ α ∈ I, ∑ δ ∈ positiveMultiples U α, d δ = 0) ∧
        ∀ᶠ t in l, (∀ P ∈ parabolics R a, c t P = c₁ P) ∧
          ∀ P, comparisonPrime R a (c t) P = comparisonPrime R a c₁ P) ∧
      (¬ X.stabilizer C ≤ ω.ker → ∀ f, W f = 0 ∧ K f = 0) ∧
      (∀ᶠ t in l, ∀ b f, W (H.compactCut b f) t = b y * W f t) ∧
      (∀ f z, Tendsto (W f) l (𝓝 z) → ∀ b, K (H.compactCut b f) = b y * z) ∧
      ∀ (f : H.ac) (g : SchwartzBruhat (rationalPoints G)),
        (∀ x, H.height x = y → g x = f.val x) →
        K g = modifiedAlmostJ X J Q C m ω ρ f

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ModifiedIntegralLaws
