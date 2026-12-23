import Langlands.Stabilization.Global.HeckeComponent

/-! # Weighted pullback and the ordinary discrete coefficients -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.Analysis.OperatorIdeals
open Langlands.Stabilization.Geometric Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global

universe w u
variable {F : Type} [Field F] [NumberField F] {X X' : HeckeStage F}

/-- Pullback along a morphism of groups over the ground field and
multiplication by an automorphic character of the covering group. -/
structure HeckeTwist (X X' : HeckeStage F) where
  p : X'.G ⟶ X.G
  χ : AdelicGroupPoints F X'.G →ₜ* ℂˣ
  rational : ∀ x ∈ AdelicGroupPoints.rationalSubgroup F X'.G, χ x = 1
  unitary : ∀ x, ‖(χ x : ℂ)‖ = 1
  maps : ∀ f : X.D.space, (fun x => (χ x : ℂ) * f.val (AdelicGroupPoints.map F _ _ p x)) ∈
    X'.D.space

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar

namespace HeckeTwist

def pull (T : HeckeTwist X X') : X.D.space →ₗ[ℂ] X'.D.space where
  toFun f := ⟨_, T.maps f⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add ..)
  map_smul' a _ := Subtype.ext (funext fun _ => mul_left_comm _ a _)

def Conjugate {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E] [CompleteSpace E']
    (U : E →L[ℂ] E) (V : E' →L[ℂ] E') : Prop :=
  IsTraceClass U ∧ ∃ e : E ≃ₗᵢ[ℂ] E', V = isometryConj e U

/-- Match occurrences in a single inducing term, including absence.
The operator is the action of the intertwiner on the multiplicity space. -/
def Term {H H' : Type} [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H']
    (D : TraceTerm.{0,0} H) (D' : TraceTerm.{0,0} H')
    (π : UnitaryClass.{0,0} H) (π' : UnitaryClass.{0,0} H') : Prop :=
  (π ∈ Set.range D.classOf ↔ π' ∈ Set.range D'.classOf) ∧
  ∀ j k, D.classOf j = π → D'.classOf k = π' →
    Conjugate ((D.model j).multiplicityOperator D.U D.commute)
      ((D'.model k).multiplicityOperator D'.U D'.commute)

variable {Y : Site.{w} F} {Y' : Site.{u} F}

/-- Include classes whose coefficient may be zero. -/
abbrev Fibre (C : HeckeComponent Y X) (t : ℝ) :=
  {π // π ∈ C.part.data.atRadius t ∧ π.HasCharacter C.part.A.onKernel}

/-- Spectral transport before taking any trace. The two projected test
lifts are taken simultaneously for all classes at the given radius. -/
structure Spectral (T : HeckeTwist X X') (C : HeckeComponent Y X) (C' : HeckeComponent Y' X')
    (t : ℝ) where
  index : C.part.data.family.ι ≃ C'.part.data.family.ι
  weight : ∀ i, C'.part.data.family.weight (index i) = C.part.data.family.weight i
  classes : Fibre C t ≃ Fibre C' t
  terms : ∀ i π, Term (C.part.data.family.term i) (C'.part.data.family.term (index i))
    π.val (classes π).val
  operators : ∀ f : X.D.space, ∃ g : C.part.A.D.normOne, ∃ g' : C'.part.A.D.normOne,
    C.part.A.project g = (C.restrict f).val ∧ C.part.Estimated t g ∧
    C'.part.A.project g' = (C'.restrict (T.pull f)).val ∧ C'.part.Estimated t g' ∧
    ∀ π : Fibre C t, C.part.data.aDisc π.val ≠ 0 →
      Conjugate (π.val.model.integrated C.part.dg g.val)
        ((classes π).val.model.integrated C'.part.dg g'.val)

structure Spectral.Agrees {C : HeckeComponent Y X} {C' : HeckeComponent Y' X'}
    {T : HeckeTwist X X'} {t : ℝ} (R : T.Spectral C C' t) : Prop where
  coefficients : ∀ π : Fibre C t, C'.part.data.aDisc (R.classes π).val = C.part.data.aDisc π.val
  support : ∃ e : C.part.support t ≃ C'.part.support t, ∀ π, ∀ b : Fibre C t,
    π.val = b.val → (e π).val = (R.classes b).val
  invariant : (C'.invariant t).comp T.pull = C.invariant t

end HeckeTwist

/-- Coefficient transport and the resulting equality of the ordinary
invariant distributions, before stabilization. -/
def HeckeTwistStatement : Prop :=
  HeckeComponentStatement.{w} → HeckeComponentStatement.{u} →
  ∀ {F : Type} [Field F] [NumberField F] {X X' : HeckeStage F}
    {Y : Site.{w} F} {Y' : Site.{u} F} {C : HeckeComponent Y X} {C' : HeckeComponent Y' X'}
    {T : HeckeTwist X X'} {t : ℝ} (R : T.Spectral C C' t),
    R.Agrees

end Langlands.Stabilization.Global
