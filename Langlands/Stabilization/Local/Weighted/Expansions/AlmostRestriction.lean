import Langlands.Stabilization.Local.Weighted.Expansions.OrdinaryRestriction

/-! # Restriction of almost compact tests in compatible height coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X H : SourceSpace F}

/-- The height embedding can be affine. Left and right translations on the
source coordinates can give different homomorphisms in the model. -/
structure HeightInclusion (D : TestRestriction X H) where
  right : rationalPoints X.G →* rationalPoints H.G
  leftContinuous : Continuous D.i
  rightContinuous : Continuous right
  translate : ∀ k l x, D.j (k * x * l) = D.i k * D.j x * right l
  embed : HeightImage X.α ↪ HeightImage H.α
  height : ∀ x, (twistedHeight H.α).height (D.j x) = embed ((twistedHeight X.α).height x)

/-- Restriction by evaluation on the same inclusion as for compact tests,
together with the induced map on almost compact orbital classes. -/
structure AlmostRestriction (D : TestRestriction X H) where
  test : (twistedHeight H.α).ac →ₗ[ℂ] (twistedHeight X.α).ac
  res : (sourceChart H).almost.Q →ₗ[ℂ] (sourceChart X).almost.Q
  value : ∀ f x, (test f).val x = f.val (D.j x)
  quotient : ∀ f, res ((sourceChart H).almost.classOf f) = (sourceChart X).almost.classOf (test f)

/-- Agreement on compact classes and on the compact component at every height. -/
def AlmostRestriction.Compatible {D : TestRestriction X H} (R : AlmostRestriction D)
    (A : HeightInclusion D) : Prop :=
      (∀ f, R.test ((twistedHeight H.α).includeTest f) = (twistedHeight X.α).includeTest (D.test f)) ∧
      (∀ f, R.res ((sourceChart H).ofCompact f) = (sourceChart X).ofCompact (D.res f)) ∧
      (∀ a f, (twistedHeight X.α).slice a (R.test f) =
        D.test ((twistedHeight H.α).slice (A.embed a) f)) ∧
      (∀ a f, (sourceChart X).component a (R.res f) =
        D.res ((sourceChart H).component (A.embed a) f))

/-- MW III.2.6, extension of the two restriction maps with the compact
compatibilities and their evaluation on each height slice. -/
def AlmostRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X H : SourceSpace F}
    (D : TestRestriction X H) (A : HeightInclusion D),
    ∃! R : AlmostRestriction D, R.Compatible A

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.AlmostRestrictionStatement
