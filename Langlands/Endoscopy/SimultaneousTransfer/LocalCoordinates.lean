import Langlands.Endoscopy.SimultaneousTransfer.TransitionRows
import Langlands.Endoscopy.SimultaneousTransfer.RegularDetection
import Langlands.Endoscopy.SimultaneousTransfer.SourceRestriction
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent
import Langlands.Endoscopy.SimultaneousTransfer.LeviJacobian
import Langlands.Endoscopy.SimultaneousTransfer.LeviDiscriminant
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryTorus
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryTest

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

/-- Inputs for constructing the maps on classes from orbital integrals. -/
structure DescentLaws : Prop where
  jacobian : LeviJacobianStatement.{u}
  discriminant : LeviDiscriminantStatement.{u}
  separation : LeviSeparationStatement.{u}
  covariance : StableCovarianceStatement.{u}
  classes : StableClassRestrictionStatement.{u}
  torus : AuxiliaryTorusStatement.{u}
  orbit : AuxiliaryOrbitStatement.{u}
  test : AuxiliaryTestStatement.{u}
  stableSeparation : StableSeparationStatement.{u}
  transition : TransitionClassStatement.{u}
  paired : TransitionDensityStatement.{u}
  locallyConstant : StableLocalStatement.{u}
  strong : StrongDensityStatement.{u}

/-- Combine the class, orbital and density inputs with the change of variables
and test function theorems. -/
theorem DescentLaws.of_restriction (classes : StableClassRestrictionStatement.{u})
    (orbit : AuxiliaryOrbitStatement.{u}) (separate : StableSeparationStatement.{u})
    (transition : TransitionClassStatement.{u}) (paired : TransitionDensityStatement.{u})
    (locality : StableLocalStatement.{u}) (strong : StrongDensityStatement.{u}) :
    DescentLaws.{u} :=
  ⟨leviJacobian, leviDiscriminant, leviSeparation, stableCovariance, classes, auxiliaryTorus,
    orbit, auxiliaryTest, separate, transition, paired, locality, strong⟩

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A source space in rational coordinates with convergent orbital integrals. -/
structure SourceSpace where
  G : GroupScheme (Spec (CommRingCat.of F))
  [aff : IsAffine G.X.left]
  [affine : IsAffineHom G.X.hom]
  [finite : LocallyOfFiniteType G.X.hom]
  α : G ≅ G
  D : Source α
  d : D.Converges

/-- A stable space with its auxiliary central extension, character and measures. -/
structure StableSpace where
  H : GroupScheme (Spec (CommRingCat.of F))
  J : GroupScheme (Spec (CommRingCat.of F))
  [affH : IsAffine H.X.left]
  [affJ : IsAffine J.X.left]
  [affine : IsAffineHom H.X.hom]
  [finiteH : LocallyOfFiniteType H.X.hom]
  [finiteJ : LocallyOfFiniteType J.X.hom]
  θ : H ≅ H
  φ : J ≅ J
  E : Auxiliary θ φ
  S : Stable E
  s : S.Converges
  coherent : S.Coherent
  central : S.CentralMeasures
  tori : S.TorusMeasures

attribute [instance] SourceSpace.aff SourceSpace.affine SourceSpace.finite
  StableSpace.affH StableSpace.affJ StableSpace.affine StableSpace.finiteH StableSpace.finiteJ

variable {F} (X M : SourceSpace F) (Y V : StableSpace F)

abbrev SourceSpace.tests : Tests.{u,u} := X.D.tests X.d
abbrev StableSpace.tests : Tests.{u,u} := Y.S.tests Y.s

/-- Transfer data for one occurrence, with no existence assumption on transfers. -/
structure LocalMatching where
  N : NormData X.α Y.θ
  A : Factors N X.D Y.S
  measures : N.CompatibleMeasures X.D Y.S
  reps : ∀ δ : N.rows Y.E, N.Representatives Y.E δ.val

/-- The restriction data determine the source constant term. -/
structure SourceLevi where
  L : LeviCoordinates X.α M.α
  measures : SourceRestriction L X.D M.D

/-- The auxiliary restriction uses compatible central characters. -/
structure TargetLevi where
  W : AuxiliaryLevi Y.E V.E
  character : W.SameCharacter Y.S V.S
  measures : W.Measures Y.S V.S

/-- A symmetry with a specified multiplier and identified downstairs data. -/
structure Symmetry where
  C : Transition Y.S Y.S
  I : ChartIso Y.θ Y.θ
  aligned : C.Aligned I

variable {X M Y V} (laws : DescentLaws.{u}) [CharZero F]

namespace LocalMatching
variable (A : LocalMatching X Y)

abbrev rows : Matching X.tests Y.tests := A.A.rows X.d Y.s A.reps

include laws in
theorem determines : A.rows.Determines :=
  A.A.determines X.d Y.s _ laws.locallyConstant laws.strong Y.coherent Y.tori

/-- Transfer on a single pair, conditional on individual matching of tests. -/
def transfer (existsTests : A.rows.ExistsMatches) : X.tests.Q →ₗ[ℂ] Y.tests.Q :=
  (transferDescent _ _ A.rows existsTests (A.determines laws)).exists.choose

theorem isTransfer (existsTests : A.rows.ExistsMatches) :
    A.rows.IsTransfer (A.transfer laws existsTests) :=
  (transferDescent _ _ A.rows existsTests (A.determines laws)).exists.choose_spec

end LocalMatching

namespace SourceLevi
variable (L : SourceLevi X M)

def constant : X.tests.Q →ₗ[ℂ] M.tests.Q :=
  (L.measures.descent X.d M.d laws.jacobian laws.discriminant parabolicOrbit parabolicTest
    laws.separation).exists.choose

theorem eval (p : L.L.regular) (x : X.tests.Q) :
    M.tests.eval p.val (L.constant laws x) = X.tests.eval (L.L.ambient p) x :=
  (L.measures.descent X.d M.d laws.jacobian laws.discriminant parabolicOrbit parabolicTest
    laws.separation).exists.choose_spec.1 p x

theorem onTests (f : SchwartzBruhat (rationalPoints X.G)) :
    ∃ g : SchwartzBruhat (rationalPoints M.G), (∀ y, g y = L.L.chart.constant X.D.ω f y) ∧
      L.constant laws (X.tests.classOf f) = M.tests.classOf g :=
  (L.measures.descent X.d M.d laws.jacobian laws.discriminant parabolicOrbit parabolicTest
    laws.separation).exists.choose_spec.2 f

end SourceLevi

namespace TargetLevi
variable (W : TargetLevi Y V)

def restrict : Y.tests.Q →ₗ[ℂ] V.tests.Q :=
  (StableRestriction.descent W.W Y.s V.s Y.coherent V.coherent V.central W.character W.measures
    laws.covariance laws.classes laws.torus laws.jacobian laws.discriminant laws.orbit laws.test
    laws.stableSeparation).exists.choose

theorem eval (p : W.W.up.regular) (x : Y.tests.Q) :
    V.tests.eval p.val (W.restrict laws x) = Y.tests.eval (W.W.up.ambient p) x :=
  (StableRestriction.descent W.W Y.s V.s Y.coherent V.coherent V.central W.character W.measures
    laws.covariance laws.classes laws.torus laws.jacobian laws.discriminant laws.orbit laws.test
    laws.stableSeparation).exists.choose_spec.1 p x

theorem onTests (f : Y.E.testSpace Y.S.χ) :
    ∃ g : V.E.testSpace V.S.χ, (∀ y, g.val y = W.W.constant Y.S f y) ∧
      W.restrict laws (Y.tests.classOf f) = V.tests.classOf g :=
  (StableRestriction.descent W.W Y.s V.s Y.coherent V.coherent V.central W.character W.measures
    laws.covariance laws.classes laws.torus laws.jacobian laws.discriminant laws.orbit laws.test
    laws.stableSeparation).exists.choose_spec.2 f

end TargetLevi

namespace Symmetry
variable (c : Symmetry Y)

private theorem descends (h : DescentLaws.{u}) :
    ∃! b : Y.tests.Q ≃ₗ[ℂ] Y.tests.Q,
      (∀ f, b (Y.tests.classOf f) = Y.tests.classOf (c.C.tests f)) ∧
      ∀ p q, c.I.paired Y.E Y.E p q → ∀ x,
        Y.tests.eval q (b x) = (c.C.weight p.val q.val : ℂ) * Y.tests.eval p x :=
  c.aligned.descent Y.s Y.s Y.coherent h.covariance h.transition h.paired
    (h.locallyConstant _ _ _ _ _ _ Y.coherent Y.tori Y.s)
    (h.locallyConstant _ _ _ _ _ _ Y.coherent Y.tori Y.s)

def action : Y.tests.Q ≃ₗ[ℂ] Y.tests.Q := (c.descends laws).exists.choose

theorem onTests (f : Y.E.testSpace Y.S.χ) :
    c.action laws (Y.tests.classOf f) = Y.tests.classOf (c.C.tests f) :=
  (c.descends laws).exists.choose_spec.1 f

theorem eval (p q : Regular Y.φ) (pq : c.I.paired Y.E Y.E p q) (x : Y.tests.Q) :
    Y.tests.eval q (c.action laws x) = (c.C.weight p.val q.val : ℂ) * Y.tests.eval p x :=
  (c.descends laws).exists.choose_spec.2 p q pq x

end Symmetry

/-- Closure only modulo the stable kernel allows different representatives
of the same isomorphism on tests. -/
structure Symmetries (Y : StableSpace F) where
  members : Set (Symmetry Y)
  one : ∃ c ∈ members, ∀ f, Y.tests.classOf (c.C.tests f) = Y.tests.classOf f
  mul : ∀ a ∈ members, ∀ b ∈ members, ∃ c ∈ members, ∀ f,
    Y.tests.classOf (c.C.tests f) = Y.tests.classOf (a.C.tests (b.C.tests f))
  inv : ∀ a ∈ members, ∃ b ∈ members, ∀ f,
    Y.tests.classOf (a.C.tests (b.C.tests f)) = Y.tests.classOf f

def Symmetries.group (R : Symmetries Y) : Subgroup (Y.tests.Q ≃ₗ[ℂ] Y.tests.Q) where
  carrier := {e | ∃ c ∈ R.members, c.action laws = e}
  one_mem' := by
    obtain ⟨c, hc, h⟩ := R.one
    refine ⟨c, hc, ?_⟩
    ext x
    obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective x
    exact (c.onTests laws f).trans (h f)
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, h⟩ := R.mul a ha b hb
    refine ⟨c, hc, ?_⟩
    ext x
    obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective x
    change c.action laws (Y.tests.classOf f) = a.action laws (b.action laws (Y.tests.classOf f))
    exact ((c.onTests laws f).trans (h f)).trans
      ((congrArg (a.action laws) (b.onTests laws f)).trans
        (a.onTests laws (b.C.tests f))).symm
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, h⟩ := R.inv a ha
    refine ⟨b, hb, ?_⟩
    apply eq_inv_of_mul_eq_one_right
    ext x
    obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective x
    change a.action laws (b.action laws (Y.tests.classOf f)) = Y.tests.classOf f
    exact (congrArg (a.action laws) (b.onTests laws f)).trans
      ((a.onTests laws (b.C.tests f)).trans (h f))

end Langlands.Endoscopy.SimultaneousTransfer
