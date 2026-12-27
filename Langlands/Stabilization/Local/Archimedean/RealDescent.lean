import Langlands.Stabilization.Local.Archimedean.RealSupportDetection
import Langlands.Stabilization.Local.Archimedean.LeviCancellation
import Langlands.Stabilization.Local.Archimedean.TriangularDescent

/-! # Simultaneous descent of the three real compact variants (MW IX.5.14) -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Finset
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean

namespace Langlands.Stabilization.Local.Archimedean
open WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- The geometric data for a pair of real Levis. Both the twist and the ambient
test coordinates are fixed by the endpoints. -/
structure RealLeviPair (M G : RealLevi) where
  D : LeviChart G.α M.α
  compatible : leviCharacter D G.D.ω = M.D.ω
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  [meas : MeasurableSpace E]
  [borel : BorelSpace E]
  R : Finset E
  a : Submodule ℝ E
  data : RealJData D R a
  integrable : ∀ (t : OrbitalDatum data.neutral) (f : M.smoothTest),
    Integrable (weightedOrbit (rationalTwist M.α) t.point (data.neutral_le t.point)
      (leviCharacter D G.D.ω) f) t.orbit.ν

attribute [instance] RealLeviPair.norm RealLeviPair.inner RealLeviPair.fd
  RealLeviPair.meas RealLeviPair.borel

/-- Use the source character, measures and tests in the real weighted integral. -/
def RealLeviPair.ambient {M G : RealLevi} (P : RealLeviPair M G) :
    WeightedAmbient M.α M.V G.tests where
  G := G.G
  θ := G.α
  D := P.D
  E := P.E
  R := P.R
  a := P.a
  X := P.data
  w := G.D.ω
  dg := G.D.dg
  V := G.V
  K := G.K
  r := G.r
  realize := LinearEquiv.refl ℂ _
  integrable := P.integrable

variable {Idx : Type} [PartialOrder Idx] (X : Idx → RealLevi)

/-- Coherence of the orbital spans and existence of the uniquely normalized
weighted pairings. `pairing` is a proposition about `weightedJ`. -/
structure RealLeviArray where
  pair : ∀ M G, M ≤ G → RealLeviPair (X M) (X G)
  S : ∀ M, Submodule ℂ ((X M).smoothTest →ₗ[ℂ] ℂ)
  span : ∀ M G h, S M = (pair M G h).ambient.span
  regular : ∀ M p, realSourceForm (X M).V (X M).D p (X M).orbital ∈ S M
  pairing : ∀ M G h, ∃! P, (pair M G h).ambient.Evaluates P

namespace RealLeviArray
variable {X} (Y : RealLeviArray X)

/-- The leading weighted row of IX.5.13 (1), extended by zero outside its interval. -/
def J (M : Idx) (δ : Y.S M) (G : Idx) : (X G).tests.Test →ₗ[ℂ] ℂ :=
  if h : M ≤ G then (Y.pair M G h).ambient.J (Y.pairing M G h) (X M).D.dg
    (Y.S M) (Y.span M G h) δ else 0

variable [Fintype Idx]

/-- The ordinary leading identity used in IX.5.14 (4), before compact subtraction.
On a family killing all higher ordinary rows the sum of actual weighted integrals
evaluates the remaining ordinary row by cutoffs. -/
def LeadingEvaluation
    (φ : ∀ M G, (X G).tests.Test →ₗ[ℂ] (X M).Iac) : Prop :=
  ∀ M x, (∀ L, M < L → rowValue (A := fun i => (X i).tests) (φ L) x = 0) →
    (X M).EvaluatedBy (rowValue (A := fun i => (X i).tests) (φ M) x)
      (fun δ => rowValue (A := fun i => (X i).tests) (Y.J M δ) x)

/-- The compact variant computed on the upper interval with the original IX.5.13
recursion. -/
def compact (C : CompactSystem (fun i => (X i).tests)) (M : Idx) (δ : Y.S M)
    (G : Set.Ici M) : (X G.val).tests.Test →ₗ[ℂ] ℂ :=
  realCompactIntegral (upperSystem C M) (fun L => (Y.pair M L.val L.property).ambient)
    (fun L => Y.pairing M L.val L.property) (X M).D.dg (Y.S M)
    (fun L => Y.span M L.val L.property) δ G

end RealLeviArray

/-- IX.5.9, IX.5.11 and IX.5.13 (2) under the leading identities, the support
bound for the real weighted integral, proper descent and spectral hypotheses.
The three right sides on tests factor through the compact orbital quotient. -/
def RealDescentStatement : Prop :=
  ∀ {Idx : Type} [PartialOrder Idx] [Fintype Idx] (X : Idx → RealLevi) (Y : RealLeviArray X)
    (C : CompactSystem (fun i => (X i).tests))
    (ψ φ : ∀ M G, (X G).tests.Test →ₗ[ℂ] (X M).Iac)
    (j : ∀ M, (X M).tests.Q →ₗ[ℂ] (X M).Iac)
    (θ : ∀ M L, (X L).Iac →ₗ[ℂ] (X M).Iac)
    (D : ∀ M R, (X M).Iac →ₗ[ℂ] (X R).Iac)
    (d : Idx → Idx → Idx → Idx → ℂ)
    (g : ∀ (_ _ G L : Idx), (X G).tests.Test →ₗ[ℂ] (X L).tests.Test)
    (H : ∀ M, EllipticHeights.{0,0,0,0,0,0,0} C M (ψ M) (j M)),
    (∀ M, (X M).Includes (j M)) →
    (∀ M G, ¬ M ≤ G → ψ M G = 0) →
    (∀ M f, ψ M M f = j M ((X M).tests.classOf f)) →
    (∀ M G f, ψ M G f ∈ (X M).finiteClasses) →
    (∀ M G f, φ M G f - ψ M G f = ∑ L ∈ univ.filter (M < ·), θ M L (ψ L G f)) →
    Y.LeadingEvaluation φ →
    (∀ M G f, HasRealOrbitalBound (X M).α (fun δ => Y.J M δ G f)) →
    ProperThetaDescent (V := fun M => (X M).Iac) C ψ D d g →
    (∀ M q, (∀ R, R < M → D M R (j M q) = 0) →
      (∀ π Z, (H M).B π 0 Z (j M q) = 0) → j M q = 0) →
    (∀ M G f, C.compactTheta (ψ M) G ((X G).tests.classOf f) = rationalTheta C (ψ M) G f ∧
      C.compactTheta (φ M) G ((X G).tests.classOf f) = rationalTheta C (φ M) G f) ∧
    ∀ M (δ : Y.S M) (G : Set.Ici M) f,
      C.compactTheta (Y.J M δ) G.val ((X G.val).tests.classOf f) = Y.compact C M δ G f

end Langlands.Stabilization.Local.Archimedean
