import Langlands.Stabilization.Local.WeightedPadic.RationalDescent
import Langlands.Stabilization.Local.WeightedPadic.VirtualWeighted

/-! # Finite block comparisons for descent under twisted induction -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open TraceFormula.Ordinary.WeightedCharacter WeightedReal
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {Q : SourceLevi M N} {d : Weighted.HeightImage N.α ≃+ Γ}
  {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}

namespace RationalChambers

/-- Compression at a single parameter. The integrated action has image in the given block. -/
structure Compression (C : RationalChambers L e R b) (π : TemperedOmega.{u} M)
    (s : RealTorus Λ) (f : SchwartzBruhat (rationalPoints X.G)) where
  level : OpenSubgroup (rationalPoints X.G)
  D : C.Block π
  S : Set (RealTorus Λ)
  block : C.IsWeightBlock π level D S
  U : C.Space π →ₗ[ℂ] D.H
  factors : ∀ R₀ P, SameRestriction C.baseChart e π R₀ → Induces C.baseChart e π R₀ P →
    (P.integrated X.D.dg s f).val = D.incl.comp U

namespace Compression
variable {π : TemperedOmega.{u} M} {s : RealTorus Λ} {f : SchwartzBruhat (rationalPoints X.G)}
    (A : C.Compression π s f)

def testOp : A.D.H →L[ℂ] A.D.H := (A.U.comp A.D.incl).toContinuousLinearMap

/-- Trace using the pole-free fraction of the block. -/
def value : ℂ := weightedBlock (A.D.weight s) A.testOp

/-- Chamber trace before division by theta. -/
def raw (T : Finset B) (ℓ : StrongDual ℝ b) : ℂ :=
  weightedBlock (RegularWeight.chamber b (A.D.J s) (A.D.opp s) T ℓ) A.testOp

/-- A comparison before taking the weight. Allow a finite sum of matrix coefficients,
continuous scalar multipliers and root factors with trivial first-order correction. -/
def Compares (c : Finset B → StrongDual ℝ b → ℂ) : Prop :=
  s ∈ A.S ∧ ∃ (n : ℕ) (p : Fin n → StrongDual ℝ b → ℂ)
    (l : Fin n → StrongDual ℂ (A.D.H →L[ℂ] A.D.H))
    (t : Fin n → Finset B) (g : Fin n → B → ℝ → ℂ),
    (∀ i, ContinuousAt (p i) 0 ∧ t i ⊆ R ∧
      ∀ α ∈ t i, g i α 0 = 1 ∧ HasDerivAt (g i α) 0 0) ∧
    (∀ W, ∑ i, p i 0 * l i W = weightedBlock W A.testOp) ∧
    ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ b), ∀ T ∈ parabolics R b,
      c T ℓ = ∑ i, p i ℓ * correct b (t i) (g i)
        (fun U x => l i (RegularWeight.chamber b (A.D.J s) (A.D.opp s) U x)) T ℓ

end Compression
end RationalChambers

/-- For a realization of the inducing family, regularity on the smaller torus
and simultaneous comparisons with a single block for the composite parabolic. -/
def DescentGeometry.Blocks (G : DescentGeometry C Q d) (τ : TemperedOmega.{u} N)
    (π : RealTorus Γ → TemperedOmega.{u} M) : Prop :=
  ∀ f : SchwartzBruhat (rationalPoints X.G),
    (∃ p q : Γ →₀ ℂ, ∀ ν : RealTorus Γ, laurent q (fun x => phase x ν) ≠ 0 ∧
      ∃ A : C.Compression (π ν) 0 f,
        A.value = (laurent q (fun x => phase x ν))⁻¹ * laurent p (fun x => phase x ν)) ∧
    ∃ S : Set (RealTorus Γ), Dense S ∧ ∀ ν ∈ S,
      ∃ A : G.A.Compression τ ν f, ν ∈ A.S ∧
        (∃ T : C.Compression (π ν) 0 f, T.Compares (inducedFamily R b G.a A.raw)) ∧
        ∀ Z, G.factor Z ≠ 0 → ∀ h : SchwartzBruhat (rationalPoints (G.piece Z).Y.G),
          (∀ y, h y = (G.piece Z).outer.L.chart.constant X.D.ω f y) →
          ∃ T : (G.piece Z).system.Compression τ ν h,
            T.Compares (fun U => A.raw ((G.piece Z).S ∪ U))

/-- Finite-level analytic input for the admissible inducing character. -/
def NestedBlockComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M N : SourceSpace F}
    {L : SourceLevi X M} {Q : SourceLevi M N}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
    {e : Weighted.HeightImage M.α ≃+ Λ} {d : Weighted.HeightImage N.α ≃+ Γ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}
    (G : DescentGeometry C Q d),
    FullLattice Λ → FullLattice Γ → UnitaryCharacter X → AdmissibleCharacter N →
    ∀ (τ : TemperedOmega.{u} N) R₀ I, SameRestriction Q d τ R₀ → Induces Q d τ R₀ I →
      ∃ π, RealizesInduction τ I π ∧ G.Blocks τ π

/-- Descent from the admissible finite-level comparisons and the character theorems. -/
def DescentFromBlocksStatement : Prop :=
  CentralVanishingStatement.{u,v,r} → CentralVanishingStatement.{u,w,r} →
  TwistedInductionStatement.{u,w,0} → RationalWeightedCharacterStatement.{u,w,0,r} →
  VirtualWeightedStatement.{u,v,r} → NestedBlockComparisonStatement.{u,v,w,r} →
  RationalDescentStatement.{u,v,w,r}

#check DescentFromBlocksStatement
#check NestedBlockComparisonStatement

end Langlands.Stabilization.Local.WeightedPadic
