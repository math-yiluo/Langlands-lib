import Langlands.Stabilization.Local.Weighted.LocalRows
import Langlands.Stabilization.Local.Weighted.SourceStabilityStatement

/-! # Restriction of regular weighted orbital integrals and their invariant recursion -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm QuotientIntegration HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M H R : SourceSpace F}
  {L : SourceLevi X M} {K : SourceLevi H R}

/-- Quotient by the neutral centralizer used in the source orbital measure. -/
abbrev OrbitDomain (X : SourceSpace F) (p : Regular X.α) :=
  LeftQuotient (neutralPoints (X.D.model p).i)

/-- The weight on the quotient is taken with the measure on the real
relative space fixed in the construction of Arthur's family. -/
def orbitalIntegrand (X : SourceSpace F) (p : Regular X.α) (w : OrbitDomain X p → ℝ)
    (f : SchwartzBruhat (rationalPoints X.G)) (x : OrbitDomain X p) : ℂ :=
  weightedOrbit (rationalTwist X.α) p.val (X.D.le p) X.D.ω f x * w x

def regularJ (X : SourceSpace F) (p : Regular X.α) (w : OrbitDomain X p → ℝ)
    (f : SchwartzBruhat (rationalPoints X.G)) : ℂ :=
  sqrtDiscriminant X.α p.val * ∫ x, orbitalIntegrand X p w f x ∂(X.D.neutral p).ν

/-- A map of compact test spaces with restriction along the inclusion of
spaces and the induced map on invariant quotients. -/
structure TestRestriction (X H : SourceSpace F) where
  j : rationalPoints X.G → rationalPoints H.G
  i : rationalPoints X.G →* rationalPoints H.G
  test : SchwartzBruhat (rationalPoints H.G) →ₗ[ℂ] SchwartzBruhat (rationalPoints X.G)
  value : ∀ f x, test f x = f (j x)
  res : H.tests.Q →ₗ[ℂ] X.tests.Q
  quotient : ∀ f, res (H.tests.classOf f) = X.tests.classOf (test f)

/-- Compatibility at one strongly regular point under the quotient
bijection of III.2.3(3). -/
structure RegularOrbitMap (D : TestRestriction X H) (p : Regular X.α) (q : Regular H.α) where
  e : OrbitDomain X p ≃ᵐ OrbitDomain H q
  measure : MeasurePreserving e (X.D.neutral p).ν (H.D.neutral q).ν
  inclusion : ∀ x, e (Quotient.mk _ x) = Quotient.mk _ (D.i x)
  conjugate : ∀ x, D.j ((rationalTwist X.α).conj x p.val) =
    (rationalTwist H.α).conj (D.i x) q.val
  character : ∀ x, X.D.ω x = H.D.ω (D.i x)
  kernel : neutralPoints (X.D.model p).i ≤ X.D.ω.ker ↔ neutralPoints (H.D.model q).i ≤ H.D.ω.ker
  disc : sqrtDiscriminant X.α p.val = sqrtDiscriminant H.α q.val
  w : OrbitDomain X p → ℝ
  w' : OrbitDomain H q → ℝ
  weight : ∀ x, w x = w' (e x)

set_option maxHeartbeats 1000000 in
/-- The diagrams for the ordinary calculation of III.2.7. The lower
integral comparison is used on almost compact classes. -/
structure OrdinaryRestriction (A : InvariantInputs L) (B : InvariantInputs K)
    (D : TestRestriction X H) (resM : R.tests.Q →ₗ[ℂ] M.tests.Q) where
  point : L.L.regular → K.L.regular
  orbit : ∀ p, RegularOrbitMap D (L.L.ambient p) (K.L.ambient (point p))
  row : ∀ p : L.L.regular, resM.dualMap (M.tests.eval p.val) = R.tests.eval (point p).val
  span : regularGeom L ≤ Submodule.span ℂ (Set.range fun p : L.L.regular => M.tests.eval p.val)
  source : ∀ p : L.L.regular, ∀ hp : M.tests.eval p.val ∈ sourceGeom M, ∀ f,
    A.J ⟨_, hp⟩ f = regularJ X (L.L.ambient p) (orbit p).w f
  model : ∀ p : L.L.regular, ∀ hp : R.tests.eval (point p).val ∈ sourceGeom R, ∀ f,
    B.J ⟨_, hp⟩ f = regularJ H (K.L.ambient (point p)) (orbit p).w' f
  index : A.Λ ≃ B.Λ
  almost : ∀ l, (sourceChart (B.levis (index l)).Y).almost.Q →ₗ[ℂ]
    (sourceChart (A.levis l).Y).almost.Q
  phi : ∀ l f, A.φ l (D.test f) = almost l (B.φ (index l) f)
  lower : ∀ l (p : L.L.regular) (hp : M.tests.eval p.val ∈ sourceGeom M)
    (hq : R.tests.eval (point p).val ∈ sourceGeom R) f,
    A.lower l ⟨_, hp⟩ (almost l f) = B.lower (index l) ⟨_, hq⟩ f

/-- Change of variables for the raw weighted integral, followed by the
restriction identity for the invariant integral on regular support. -/
def OrdinaryRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X H : SourceSpace F) (D : TestRestriction X H),
    (∀ (p : Regular X.α) (q : Regular H.α) (E : RegularOrbitMap D p q)
      (f : SchwartzBruhat (rationalPoints H.G)),
      (Integrable (orbitalIntegrand X p E.w (D.test f)) (X.D.neutral p).ν ↔
        Integrable (orbitalIntegrand H q E.w' f) (H.D.neutral q).ν) ∧
      regularJ X p E.w (D.test f) = regularJ H q E.w' f) ∧
    ∀ {M R : SourceSpace F} (L : SourceLevi X M) (K : SourceLevi H R)
      (A : InvariantInputs L) (B : InvariantInputs K) (resM : R.tests.Q →ₗ[ℂ] M.tests.Q)
      (_ : OrdinaryRestriction A B D resM), ∀ v ∈ regularGeom L,
      resM.dualMap v ∈ regularGeom K ∧ ∀ f, A.integral v (D.res f) = B.integral (resM.dualMap v) f

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.OrdinaryRestrictionStatement
