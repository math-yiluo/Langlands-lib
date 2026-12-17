import Langlands.Endoscopy.SimultaneousTransfer.OrbitRestriction
import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit
import Langlands.GroupScheme.Absolute.Borel
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open QuotientIntegration HarmonicAnalysis
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Preservation of a geometric Borel pair by the twisted adjoint action. -/
def TwistedSemisimple (θ : G ≅ G) (p : rationalPoints G) : Prop :=
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  let a := b.mapIso (adjointAt θ p)
  ∃ (B : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
    (T : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
    (i : B ⟶ b.obj G) (j : T.toGrp ⟶ b.obj G),
    IsBorelPair i j ∧ ∃ (e : B ≅ B) (d : T.toGrp ≅ T.toGrp),
      i ≫ a.hom = e.hom ≫ i ∧ j ≫ a.hom = d.hom ≫ j

/-- A smooth affine model of the full centralizer of a semisimple point. -/
structure SemisimpleModel (θ : G ≅ G) (p : rationalPoints G) where
  semisimple : TwistedSemisimple θ p
  Z : GroupScheme (Spec (CommRingCat.of F))
  [smooth : Smooth Z.X.hom]
  [affine : IsAffineHom Z.X.hom]
  i : Z ⟶ G
  represents : (endomorphismFixedSubgroup (adjointAt θ p).hom).IsRepresentedBy i

attribute [instance] SemisimpleModel.smooth SemisimpleModel.affine

/-- The two strong regularity properties of a semisimple point. -/
structure RegularModel (θ : G ≅ G) (p : rationalPoints G) extends SemisimpleModel θ p where
  commutative : IsCommMonObj Z.X
  torus : IsTorus (identityComponent Z)

/-- Index by points, independent of the choice of centralizer models. -/
abbrev Regular (θ : G ≅ G) := {p : rationalPoints G // Nonempty (RegularModel θ p)}

namespace PointInstances
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

scoped instance topology : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
scoped instance measurable : MeasurableSpace (rationalPoints G) := borel _
scoped instance borelSpace : BorelSpace (rationalPoints G) := ⟨rfl⟩
scoped instance groupTopology : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
scoped instance countableTopology : SecondCountableTopology (rationalPoints G) :=
  rationalPoint_secondCountableTopology F G
scoped instance hausdorff : T2Space (rationalPoints G) := rationalPoint_t2Space F G
scoped instance locallyCompact : LocallyCompactSpace (rationalPoints G) :=
  rationalPoint_locallyCompactSpace F G
end PointInstances

open scoped PointInstances

/-- A positive power of the geometric automorphism is inner. -/
def FiniteGeometricOuterOrder (θ : G ≅ G) : Prop :=
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  ∃ n : ℕ, 0 < n ∧ ∃ t : rationalPoints (b.obj G),
    (fun e : b.obj G ≅ b.obj G => e ≪≫ b.mapIso θ)^[n] (Iso.refl _) = (b.obj G).innerIso t

/-- Properness of the rational semisimple orbit parametrization with neutral stabilizer. -/
def SemisimpleOrbitProperStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G → ∀ (θ : G ≅ G), FiniteGeometricOuterOrder θ →
    ∀ (p : rationalPoints G) (m : SemisimpleModel θ p)
      (h : neutralPoints m.i ≤ (rationalTwist θ).centralizer p),
      IsProperMap (cosetOrbit (rationalTwist θ) p h)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The source data in a rational chart, including the normalization at each point. -/
structure Source (θ : G ≅ G) where
  reductive : IsConnectedReductive G
  finiteOrder : FiniteGeometricOuterOrder θ
  ω : rationalPoints G →* ℂˣ
  continuous : Continuous (fun x => (ω x : ℂ))
  dg : Measure (rationalPoints G)
  [haar : dg.IsHaarMeasure]
  model : ∀ p : Regular θ, RegularModel θ p.val
  le : ∀ p : Regular θ, neutralPoints (model p).i ≤ (rationalTwist θ).centralizer p.val
  neutral : ∀ p : Regular θ, OrbitMeasure dg (neutralPoints (model p).i)
  full : ∀ p : Regular θ, OrbitMeasure dg ((rationalTwist θ).centralizer p.val)
  components : ∀ p : Regular θ, Components (le p) (neutral p) (full p)

attribute [instance] Source.haar

namespace Source
variable {θ : G ≅ G} (D : Source θ)

/-- Absolute convergence of every source integral. -/
def Converges : Prop :=
  ∀ (p : Regular θ) (f : SchwartzBruhat (rationalPoints G)),
    Integrable (weightedOrbit (rationalTwist θ) p.val (D.le p) D.ω f) (D.neutral p).ν

/-- Apply the analytic inputs to the chosen measures. -/
theorem convergence [IsAffineHom G.X.hom] [CharZero F]
    (proper : SemisimpleOrbitProperStatement.{u})
    (integrable : WeightedIntegrableStatement.{u,u}) : D.Converges :=
  fun p f => integrable _ _ _ (D.le p)
    (proper G D.reductive θ D.finiteOrder p.val (D.model p).toSemisimpleModel (D.le p))
    D.dg (D.neutral p) D.ω D.continuous f

/-- The discriminant-normalized orbital form at a regular point. -/
def normalized [IsAffineHom G.X.hom] (h : D.Converges) (p : Regular θ) :
    SchwartzBruhat (rationalPoints G) →ₗ[ℂ] ℂ :=
  sqrtDiscriminant θ p.val • integrateForms (D.neutral p).ν
    (weightedRestriction (rationalTwist θ) p.val (D.le p) D.ω) (h p)

/-- Source tests for the simultaneous transfer diagram. -/
def tests [IsAffineHom G.X.hom] (h : D.Converges) : Tests.{u,u} where
  Test := SchwartzBruhat (rationalPoints G)
  haar := measureFrame
  Index := Regular θ
  orbital := D.normalized h

end Source

end Langlands.Endoscopy.SimultaneousTransfer
