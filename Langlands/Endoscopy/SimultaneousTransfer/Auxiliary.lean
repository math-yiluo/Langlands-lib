import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.GroupScheme.ZExtension
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.ConjugacyBaseChange

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances

universe u
variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}

/-- The twist becomes conjugation by a point over the algebraic closure. -/
def GeometricallyInner (θ : H ≅ H) : Prop :=
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  ∃ t : rationalPoints (b.obj H), b.mapIso θ = (b.obj H).innerIso t

/-- The central extension and compatible rational charts of the auxiliary spaces.
The maps are written with origins upstairs and its image downstairs. -/
structure Auxiliary (θ : H ≅ H) (φ : J ≅ J) where
  C : CommGroupScheme (Spec (CommRingCat.of F))
  [affineCenter : IsAffine C.toGrp.X.left]
  i : C.toGrp ⟶ J
  π : J ⟶ H
  induced : IsInducedTorus C
  closed : IsClosedSubgroup i
  central : IsCentral i
  quotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) π
  upstairs : IsQuasiSplit J
  downstairs : IsQuasiSplit H
  innerUp : GeometricallyInner φ
  innerDown : GeometricallyInner θ
  intertwines : φ.hom ≫ π = π ≫ θ.hom

attribute [instance] Auxiliary.affineCenter

/-- Strongly regular stable conjugacy in the upstairs chart is geometric conjugacy. -/
def geometricConjugate (φ : J ≅ J) (p q : rationalPoints J) : Prop :=
  let b := toAlgebraicClosure F
  let a := (GroupScheme.baseChange b).mapIso φ
  ∃ x, (rationalTwist a).conj x (baseChangeBasePoint b J p) = baseChangeBasePoint b J q

/-- A finite transversal of the rational orbits in a geometric class. -/
structure StableRepresentatives (φ : J ≅ J) (p : Regular φ) where
  reps : Finset (Regular φ)
  stable : ∀ q ∈ reps, geometricConjugate φ p.val q.val
  covers : ∀ q : rationalPoints J, geometricConjugate φ p.val q →
    ∃ r ∈ reps, ∃ x : rationalPoints J, (rationalTwist φ).conj x r.val = q
  unique : ∀ r ∈ reps, ∀ s ∈ reps, ∀ x : rationalPoints J,
    (rationalTwist φ).conj x r.val = s.val → r = s

/-- Finiteness of rational conjugacy classes in the regular stable class. -/
def StableRepresentativesStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (J : GroupScheme (Spec (CommRingCat.of F))),
    IsQuasiSplit J → ∀ φ : J ≅ J, GeometricallyInner φ →
    ∀ p : Regular φ, Nonempty (StableRepresentatives φ p)

namespace Auxiliary
variable {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ)

abbrev project := rationalPoints.map E.π
abbrev includeCenter := rationalPoints.map E.i

/-- A projected semisimple model and trivial action of its neutral points on the lift. -/
structure Projection (p : Regular φ) extends SemisimpleModel θ (E.project p.val) where
  le : neutralPoints i ≤ (rationalTwist θ).centralizer (E.project p.val)
  fixes : ∀ x : rationalPoints J, E.project x ∈ neutralPoints i →
    (rationalTwist φ).conj x p.val = p.val

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [IsAffine J.X.left]

/-- The action of the downstairs group by conjugation through arbitrary lifts. -/
structure Action where
  surjective : Function.Surjective E.project
  kernel : E.project.ker = E.includeCenter.range
  openMap : IsOpenMap E.project
  act : rationalPoints H → rationalPoints J → rationalPoints J
  lifted : ∀ x p, act (E.project x) p = (rationalTwist φ).conj x p
  continuous : ∀ p, Continuous (fun x => act x p)
  projects : ∀ x p, E.project (act x p) = (rationalTwist θ).conj x (E.project p)
  mul : ∀ x y p, act (x * y) p = act y (act x p)

end Auxiliary

/-- Lifting points and descending conjugation along the induced central extension. -/
def AuxiliaryActionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType J.X.hom] (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ),
    Nonempty E.Action

/-- The connected centralizer downstairs acts trivially on the lift. -/
def AuxiliaryProjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] (H J : GroupScheme (Spec (CommRingCat.of F)))
    (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (p : Regular φ), Nonempty (E.Projection p)

end Langlands.Endoscopy.SimultaneousTransfer
