import Langlands.Stabilization.Local.TwistedReduction
import Langlands.TraceFormula.Local.ArthurWeighted

/-! # Uniform compact bounds for central perturbations and the geometric recursion -/

noncomputable section
open Filter Topology Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm TraceFormula.Local MeasureTheory HarmonicAnalysis
open CompactSystem Weighted GMFamily
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}

/-- The quotient and perturbations of the point integral. The approach to
the identity off the root walls must be nontrivial. -/
structure PointPerturbation (L : SourceLevi X M) (p : rationalPoints M.G) where
  E : Type w
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [dim : FiniteDimensional ℝ E]
  [ms : MeasurableSpace E]
  [borel : BorelSpace E]
  R : Finset E
  a : Submodule ℝ E
  T : Type
  [finite : Fintype T]
  D : TraceFormula.Local.ArthurData X.α M.α R a T
  base : D.A.parabolic D.A.base = L.L
  jordan : D.A.Jordan p
  C : PointCentralizer M.α p
  measure : OrbitMeasure X.D.dg (D.stabilizer C)
  approach : (𝓝[offRootWalls R a F D.χ] (1 : Torus F T)).NeBot

attribute [instance] PointPerturbation.norm PointPerturbation.inner PointPerturbation.dim
  PointPerturbation.ms PointPerturbation.borel PointPerturbation.finite

variable {L : SourceLevi X M} {p : rationalPoints M.G}

/-- Coefficients may use either correction family. -/
def PointPerturbation.sum (A : PointPerturbation.{w} L p)
    (c : Torus F A.T → leviSpaces A.R A.a → ℂ) (f : X.tests.Test) (t : Torus F A.T) : ℂ :=
  ∑ l, c t l * A.D.perturbedJ A.jordan A.C A.measure X.D.ω f t l

/-- A distribution with a specified finite union of orbits carrying it. -/
def Carried (d : sourceGeom M) (O : Set (rationalPoints M.G)) : Prop :=
  FiniteOrbits (rationalTwist M.α) O ∧ d.val ∈ onSet (A := M.tests)
    (schwartzBruhatSubmodule (rationalPoints M.G)).subtype id O

/-- The input from the extension by linearity in II.1.5. Each generator
has the point formula at a point in the closure of the given support. -/
def PointExpansion (I : InvariantInputs L) : Prop :=
  ∀ d O, Carried (M := M) d O → d ∈ Submodule.span ℂ
    {e : sourceGeom M | ∃ p ∈ closure O, ∃ A : PointPerturbation.{w} L p, ∃ c, ∀ f,
      Tendsto (A.sum c f) (𝓝[offRootWalls A.R A.a F A.D.χ] 1) (𝓝 (I.J e f))}

def TwistedPerturbationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F},
    (∀ {X : SourceSpace F} (L : SourceLevi X M) (f : X.tests.Test),
      ∃ Ω : Set (rationalPoints M.G), IsCompact Ω ∧
      ∀ O, Disjoint O (saturation (Conjugators (rationalTwist M.α)) Ω) →
      ∀ p ∈ closure O, ∀ A : PointPerturbation.{w} L p,
        (∀ᶠ t in 𝓝 (1 : Torus F A.T), ∀ l,
          A.D.perturbedJ A.jordan A.C A.measure X.D.ω f t l = 0) ∧
        (∀ c, Tendsto (A.sum c f) (𝓝[offRootWalls A.R A.a F A.D.χ] 1) (𝓝 0)) ∧
        ∀ Q : ArthurCorrection A.jordan A.R A.a,
          A.D.arthurWeightedJ A.jordan Q A.C A.measure X.D.ω f = 0) ∧
    ∀ {N : Type} [PartialOrder N] [Fintype N] (G : N → SourceSpace F)
      (L : ∀ g, SourceLevi (G g) M) (I : ∀ g, InvariantInputs (L g)),
      (∀ g, PointExpansion.{w} (I g)) →
      ∀ (S : CompactSystem (fun g => (G g).tests))
        (cI : sourceGeom M → Row (fun g => (G g).tests) ℂ),
      (∀ d, S.Recursion (fun g => (I g).J d) (cI d)) →
      ∀ g f, ∃ Ω : Set (rationalPoints M.G), IsCompact Ω ∧
        ∀ d O, Carried (M := M) d O →
          Disjoint O (saturation (Conjugators (rationalTwist M.α)) Ω) → cI d g f = 0

end Langlands.Stabilization.Local.Twisted
