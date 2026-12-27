import Langlands.Stabilization.Local.Weighted.ModifiedDistributionStatement
import Langlands.Stabilization.Local.TwistedRecursion

/-! # Compact recursion with controlled face approximations -/

noncomputable section
open Filter Topology Classical MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open GMFamily HarmonicAnalysis Weighted CompactSystem
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M}

/-- The face hypotheses of `ModifiedDistributionLaws` at the split correction. -/
structure FaceControl {U : SourceLevi X M} {p : rationalPoints M.G}
    (A : PointPerturbation.{w} U p) (Q : ArthurCorrection A.jordan A.R A.a) where
  B : ∀ S, PerturbationFace A.D A.jordan A.C A.measure X.D.ω S
  hω : Continuous (fun g => (X.D.ω g : ℂ))
  heights : FaceHeights A B
  split : ∀ α ∈ (restrictedRoots A.a A.R).erase 0, ∃ r : ℝ,
    projectedRho A.a Q.roots (splitAt A.D A.jordan Q) α = r • α
  reduced : ∀ α ∈ (restrictedRoots A.a A.R).erase 0, ∃ r : ℝ,
    projectedRho A.a (indivisibleRoots Q.roots) (fun β => Q.rho β • Q.coroot β) α = r • α
  compatible : ∀ S : faces A.R A.a, ∀ α ∈ restrictedRoots A.a (leviRoots A.R S.val), α ≠ 0 →
    let D := (B S).correction
    projectedRho A.a (indivisibleRoots D.roots) (fun β => D.rho β • D.coroot β) α =
      projectedRho A.a (indivisibleRoots Q.roots) (fun β => Q.rho β • Q.coroot β) α
  nonzero : ∀ α ∈ (restrictedRoots A.a A.R).erase 0, A.D.χ α ≠ 0
  system : IndivisibleSystem Q.roots (indivisibleRoots Q.roots)
  sums : HasArthurSums A.D A.jordan Q (splitAt A.D A.jordan Q)
  multiples : ∀ α ∈ indivisibleRoots ((restrictedRoots A.a A.R).erase 0),
    ∀ n : ℕ, 0 < n → n • α ∈ (restrictedRoots A.a A.R).erase 0 → A.D.χ (n • α) = n • A.D.χ α
  density : ∀ f : SchwartzBruhat (rationalPoints X.G), ∀ᶠ t in 𝓝[A.directions] 1,
    (∀ l, Integrable (A.D.density X.D.ω A.C f t l) A.measure.ν) ∧
    ∀ S, (B S).Compatible t ∧ ∀ K, Integrable ((B S).density f t K) A.measure.ν
  r : Torus F A.T → ℝ
  s : ℝ
  positive : 0 < s
  limit : Tendsto r (𝓝[A.directions] 1) (𝓝 0)
  nonneg : ∀ᶠ t in 𝓝[A.directions] 1, 0 ≤ r t
  estimate : ∀ (f : X.tests.Test) (S : faces A.R A.a), ∃ c : ℝ, 0 < c ∧
    ∀ᶠ t in 𝓝[offRootWalls (leviRoots A.R S.val) A.a F (B S).D.χ] 1,
      ‖(B S).integral hω f - (B S).sum hω f t‖ ≤ c * r t ^ s

structure FaceSystem (L : ∀ g, SourceLevi (G g) M) where
  A : ∀ (p : rationalPoints M.G) g, PointPerturbation.{w} (L g) p
  Q : ∀ p g, ArthurCorrection (A p g).jordan (A p g).R (A p g).a
  bounds : ∀ p g, FaceControl (A p g) (Q p g)

namespace FaceSystem
variable (R : FaceSystem.{w} L)

def family (h : ∀ p g, (R.A p g).Converges (R.Q p g)) : PointFamily.{w} L :=
  ⟨R.A, R.Q, h⟩

abbrev Parameters (p : rationalPoints M.G) := ∀ g, Torus F (R.A p g).T

def error (p : rationalPoints M.G) (t : R.Parameters p) : ℝ :=
  ∑ g, |(R.bounds p g).r (t g) ^ (R.bounds p g).s|

def term (p : rationalPoints M.G) (t : R.Parameters p) (g : N) (f : (G g).tests.Test) : ℂ :=
  let A := R.A p g
  let Q := R.Q p g
  modifiedSum A.D A.jordan Q A.C A.measure (G g).D.ω (splitAt A.D A.jordan Q) f (t g)

/-- Before passing to the limit each subtraction uses the chosen representatives. -/
def approximate (S : CompactSystem (fun g => (G g).tests))
    (u : ∀ g, (G g).tests.Q → (G g).tests.Test) (p : rationalPoints M.G) (t : R.Parameters p) :
    ∀ g, (G g).tests.Q → ℂ :=
  wellFounded_lt.fix fun g lower x =>
    R.term p t g (u g x) -
      ∑ l, if h : l < g then lower l h (S.cφ l g (u g x)) else 0

end FaceSystem

def TwistedFaceLimitStatement : Prop :=
  ModifiedDistributionLaws.{w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} (R : FaceSystem.{w} L),
    ∃ h : ∀ p g, (R.A p g).Converges (R.Q p g),
    ∀ (S : CompactSystem (fun g => (G g).tests)), PointLaws (R.family h) S →
      ∀ (u : ∀ g, (G g).tests.Q → (G g).tests.Test),
      (∀ g x, (G g).tests.classOf (u g x) = x) →
      ∀ (p : rationalPoints M.G) {I : Type z} (l : Filter I) (t : I → R.Parameters p),
      (∀ g, Tendsto (fun i => t i g) l (𝓝[(R.A p g).directions] 1)) →
      Tendsto (fun i => R.error p (t i)) l (𝓝 0) ∧
      ∀ g x, Tendsto (fun i => R.approximate S u p (t i) g x) l
          (𝓝 ((R.family h).row S p g x)) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l,
          ‖(R.family h).row S p g x - R.approximate S u p (t i) g x‖ ≤ c * R.error p (t i)

end Langlands.Stabilization.Local.Twisted
