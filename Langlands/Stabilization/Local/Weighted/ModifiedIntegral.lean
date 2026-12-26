import Langlands.TraceFormula.Local.ArthurWeighted
import Langlands.Stabilization.Local.Weighted.TwistedHeight
import Langlands.Stabilization.Local.Weighted.CorrectionLimitStatement

/-! # The modified perturbation sum on the trace formula orbit measures -/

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
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {θ : G ≅ G} {τ : M ≅ M}
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {T : Type} [Fintype T]
  (X : ArthurData θ τ R a T) {p : rationalPoints M} (J : X.A.Jordan p)
  (Q : ArthurCorrection J R a)

/-- The split calculation on the same root groups and unipotent element as
the trace formula rank-one tests. -/
def splitAt : E → E :=
  modifiedRhoSplit (J.extensionLevi Q.K) Q.roots Q.U Q.tests (J.extensionUnipotent Q.K)

/-- MW II.1.4(2), allowing descent from a larger split root system. -/
def HasArthurSums (ρ : E → E) : Prop :=
  ∀ β ∈ indivisibleRoots Q.roots,
    ∑ δ ∈ positiveMultiples Q.roots β, ρ δ = Q.rho β • Q.coroot β

/-- MW II.1.5, with `ρ` on the centralizer roots before projection. -/
def modifiedFamily (ρ : E → E) (t : Torus F T) : Finset E → StrongDual ℝ a → ℂ :=
  correctionFamily a (projectedRho a Q.roots ρ) (perturbationBase a F X.χ t)

/-- Modified minus Arthur in the exponents, with one Arthur term for
each indivisible centralizer root. -/
def exponentDifference (ρ : E → E) : a → a :=
  projectedRho a Q.roots ρ -
    projectedRho a (indivisibleRoots Q.roots) (fun β => Q.rho β • Q.coroot β)

variable [IsAffineHom G.X.hom] [MeasurableSpace E] [BorelSpace E]
  (C : PointCentralizer τ p) {dg : Measure (rationalPoints G)}
  (m : OrbitMeasure dg (X.stabilizer C)) (ω : rationalPoints G →* ℂˣ)

/-- The sum of II.1.5(1) over larger Levis, using the original perturbations,
discriminants and quotient measure. -/
def modifiedSum (ρ : E → E) (f : SchwartzBruhat (rationalPoints G)) (t : Torus F T) : ℂ :=
  ∑ L : leviSpaces R a, leviCorrection R a L.val (modifiedFamily X J Q ρ t) *
    X.perturbedJ J C m ω f t L

/-- The general-position limit of the modified sum. Used at points of convergence. -/
def modifiedJ (ρ : E → E) (f : SchwartzBruhat (rationalPoints G)) : ℂ :=
  limUnder (𝓝[offRootWalls R a F X.χ] 1) (modifiedSum X J Q C m ω ρ f)

/-- Restriction to the height of the orbit for an almost compact input. -/
def modifiedAlmostJ (ρ : E → E) (f : (twistedHeight θ).ac) : ℂ :=
  modifiedJ X J Q C m ω ρ ((twistedHeight θ).slice ((twistedHeight θ).height (X.A.point p)) f)

end Langlands.Stabilization.Local.Weighted
