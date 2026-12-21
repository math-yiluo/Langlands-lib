import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates
import Langlands.Endoscopy.SimultaneousTransfer.PairAction
import Langlands.Endoscopy.SimultaneousTransfer.Irrelevant
import Langlands.Endoscopy.SimultaneousTransfer.Comparison
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter
import Langlands.Endoscopy.SimultaneousTransfer.NormClass
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryOrbit
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w

/-- Use parabolic descent of auxiliary orbital integrals and the pairing of
stable transversals under a change of auxiliary data. -/
theorem DescentLaws.of_classes (classes : StableClassRestrictionStatement.{u})
    (separate : StableSeparationStatement.{u}) (paired : TransitionDensityStatement.{u})
    (locality : StableLocalStatement.{u}) (strong : StrongDensityStatement.{u}) :
    DescentLaws.{u} :=
  of_restriction classes auxiliaryOrbit separate transitionClass paired locality strong

/-- The remaining uniform inputs for comparison of individual orbital rows. -/
structure RowLaws : Prop extends DescentLaws.{u} where
  norm : NormClassStatement.{u}
  rational : LeviClassDescentStatement.{u}
  full : LeviCentralizerStatement.{u}
  conjugacy : DiscriminantConjugacyStatement.{u}
  common : CommonDensityStatement.{u}
  ambient : AmbientDensityStatement.{u}

/-- Use geometric uniqueness of the norm class and invariance of the moving
discriminant under rational twisted conjugation. -/
theorem RowLaws.of_descent (laws : DescentLaws.{u})
    (rational : LeviClassDescentStatement.{u}) (full : LeviCentralizerStatement.{u})
    (common : CommonDensityStatement.{u}) (ambient : AmbientDensityStatement.{u}) :
    RowLaws.{u} := by
  refine ⟨laws, normClass, rational, full, ?_, common, ambient⟩
  intro F _ _ _ _ _ G _ _ α g p
  exact sqrtDiscriminant_conj α g p

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A finite list of elliptic coordinates and extended pair coordinates with
specified occurrences, local data and changes of identification. -/
structure LocalFamily where
  X : SourceSpace F
  Proper : Type w
  M : Proper → SourceSpace F
  sourceLevi : ∀ p, SourceLevi X (M p)
  Ell : Type w
  Plus : Type w
  [finiteEll : Finite Ell]
  [finitePlus : Finite Plus]
  top : Ell ↪ Plus
  Y : Plus → StableSpace F
  sym : ∀ i, Symmetries (Y i)
  Relevant : Ell → Type w
  pair : ∀ e, Relevant e → Plus
  targetLevi : ∀ e r, TargetLevi (Y (top e)) (Y (pair e r))
  Irrelevant : Ell → Type w
  auxiliary : ∀ e, Irrelevant e → StableSpace F
  other : ∀ e r, TargetLevi (Y (top e)) (auxiliary e r)
  covered : ∀ i, (∃ e, top e = i) ∨ ∃ e r, pair e r = i
  label : Plus → Option Proper
  top_iff : ∀ i, label i = none ↔ ∃ e, top e = i
  proper : ∀ e r, label (pair e r) ≠ none
  main : ∀ e, LocalMatching X (Y (top e))
  lower : ∀ p i, label i = some p → LocalMatching (M p) (Y i)

attribute [instance] LocalFamily.finiteEll LocalFamily.finitePlus

variable {F} (Z : LocalFamily.{u,w} F)

namespace LocalFamily

/-- Hypotheses on the local data before passing to orbital quotients. -/
structure Compatible : Prop where
  top : ∀ e, ∀ c ∈ (Z.sym (Z.top e)).members,
    Transition.Normalization (Z.main e).A (Z.main e).A c.C c.I
  relevant : ∀ e r p (h : Z.label (Z.pair e r) = some p),
    LeviMatching.Compatible (Z.sourceLevi p).L (Z.targetLevi e r).W (Z.main e).A
      (Z.lower p _ h).A
  action : ∀ e r p (h : Z.label (Z.pair e r) = some p),
    ∀ c ∈ (Z.sym (Z.pair e r)).members, ∃ g k,
      LeviMatching.PairAction (N := (Z.main e).N) (D := Z.X.D) (Z.sourceLevi p).L
        (Z.targetLevi e r).W (Z.lower p _ h).A c.C c.I g k
  irrelevant : ∀ e r, ∀ q : (Z.other e r).W.up.regular,
    (Z.other e r).W.up.ambient q ∈ (Z.main e).N.rows (Z.Y (Z.top e)).E →
    (Z.main e).N.locus (Z.Y (Z.top e)).E ((Z.other e r).W.up.ambient q) = ∅

/-- Individual transfer of tests on the proper pairs. -/
def LowerExists : Prop := ∀ p i (h : Z.label i = some p), (Z.lower p i h).rows.ExistsMatches

/-- Individual transfer of tests on the elliptic coordinates. -/
def TopExists : Prop := ∀ e, (Z.main e).rows.ExistsMatches

/-- Degree and subspace data for the proper Levi induction. -/
structure Grading where
  degree : Z.Proper → ℕ
  bounded : ∃ N, ∀ p, degree p < N
  reps : Set Z.Proper
  representative : ∀ p i, Z.label i = some p → p ∈ reps
  cusp : ∀ p, Submodule ℂ (Z.M p).tests.Q
  stableCusp : ∀ i, Submodule ℂ (Z.Y i).tests.Q

variable [CharZero F] (laws : DescentLaws.{u})

/-- Every map is constructed on the corresponding orbital quotient. -/
def diagram : Diagram.{u,u,w} where
  source := Z.X.tests
  Proper := Z.Proper
  levi p := (Z.M p).tests
  constant p := (Z.sourceLevi p).constant laws
  E := Z.Ell
  Plus := Z.Plus
  top := Z.top
  stable i := (Z.Y i).tests
  aut i := (Z.sym i).group laws
  Relevant := Z.Relevant
  pair := Z.pair
  restrict e r := (Z.targetLevi e r).restrict laws
  Irrelevant := Z.Irrelevant
  auxiliary e r := (Z.auxiliary e r).tests
  auxRestrict e r := (Z.other e r).restrict laws

theorem covers : (Z.diagram laws).Covered := Z.covered

def rows : (Z.diagram laws).Rows := fun e => (Z.main e).rows

theorem determination (e : (Z.diagram laws).E) : (Z.rows laws e).Determines :=
  (Z.main e).determines laws

def layers (A : Z.Grading) (low : Z.LowerExists) : Layers (Z.diagram laws) where
  degree := A.degree
  bounded := A.bounded
  reps := A.reps
  label := Z.label
  top_iff := Z.top_iff
  proper := Z.proper
  representative := A.representative
  cusp := A.cusp
  stableCusp := A.stableCusp
  transfer p i h := (Z.lower p i h).transfer laws (low p i h)

end LocalFamily

namespace LocalMatching

variable [CharZero F] (laws : RowLaws.{u}) {X M : SourceSpace F} {Y V : StableSpace F}
  (B : LocalMatching X Y)

/-- Specialization of the auxiliary transition formula to an elliptic coordinate. -/
theorem top (c : Symmetry Y) (h : Transition.Normalization B.A B.A c.C c.I) :
    B.rows.Restricts B.rows LinearMap.id (c.action laws.toDescentLaws).toLinearMap :=
  h.restricts X.d Y.s Y.s B.reps B.reps laws.paired
    (laws.strong X.G Y.H Y.J X.α Y.θ Y.φ B.N Y.E X.D.reductive X.D.finiteOrder)
    (laws.locallyConstant Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.tori Y.s)
    _ (c.eval laws.toDescentLaws)

/-- Specialization to the composite at a relevant Levi, including the normalizer action. -/
theorem relevant (D : LocalMatching M V) (L : SourceLevi X M) (W : TargetLevi Y V)
    (c : Symmetry V) (h : LeviMatching.Compatible L.L W.W B.A D.A)
    (g : rationalPoints X.G) (k : Equiv.Perm (rationalPoints M.G))
    (act : LeviMatching.PairAction (N := B.N) (D := X.D) L.L W.W D.A c.C c.I g k) :
    B.rows.Restricts D.rows (L.constant laws.toDescentLaws)
      ((c.action laws.toDescentLaws).toLinearMap.comp (W.restrict laws.toDescentLaws)) :=
  act.restricts X.d Y.s M.d V.s B.reps (fun p => NormData.consistent (D.reps p))
    h L.measures B.measures.source V.coherent V.tori laws.norm laws.rational laws.full
    laws.conjugacy orbitalCharacter laws.locallyConstant laws.common laws.paired
    _ _ (L.eval laws.toDescentLaws) (W.eval laws.toDescentLaws) _ (c.eval laws.toDescentLaws)

/-- Specialization to auxiliary restriction when the rational matching sets are empty. -/
theorem irrelevant (W : TargetLevi Y V)
    (empty : ∀ q : W.W.up.regular, W.W.up.ambient q ∈ B.N.rows Y.E →
      B.N.locus Y.E (W.W.up.ambient q) = ∅) :
    B.rows.EmptyRestriction (W.restrict laws.toDescentLaws) :=
  B.A.emptyRestriction W.W X.d Y.s V.s (fun p => NormData.consistent (B.reps p))
    laws.locallyConstant laws.ambient V.coherent V.tori empty _ (W.eval laws.toDescentLaws)

end LocalMatching

/-- Simultaneous row comparison for the diagram assembled from local data. -/
def LocalRowComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (laws : RowLaws.{u})
    (Z : LocalFamily.{u,w} F), Z.Compatible → ∀ (A : Z.Grading) (low : Z.LowerExists),
    (Z.layers laws.toDescentLaws A low).RowComparison (Z.rows laws.toDescentLaws)

end Langlands.Endoscopy.SimultaneousTransfer
