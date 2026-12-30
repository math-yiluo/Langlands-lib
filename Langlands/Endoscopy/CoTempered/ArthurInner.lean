import Langlands.Endoscopy.CoTempered.ArthurTensor
import Langlands.Endoscopy.CoTempered.StageDescent

/-! # A regular reflection inside a staged induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining
open scoped TensorProduct

universe g r u

/-- Compatibility of a pair of regular Weyl actions along a subgroup. -/
structure ArthurAction.Restriction {G H : Type g}
    [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [Group H] [TopologicalSpace H] [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {U U' : Type (max g r)} [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    {W : Type r} [AddCommGroup W] [Module ℂ W] {a : Module.End ℂ U} {b : Module.End ℂ U'}
    (A : ArthurAction.{g,r,max g r} G a) (B : ArthurAction.{g,r,max g r} H b)
    (j : H →* G) (e : W ⊗[ℂ] B.V ≃ₗ[ℂ] A.V) where
  compact : ∀ k : B.C.K, j k ∈ A.C.K
  parabolic : ∀ q : B.D.P, j q ∈ A.D.P
  direction : ∀ q : B.D.P, A.C.direction (A.D.split.projection
    ⟨j q, parabolic q⟩) = B.C.direction (B.D.split.projection q)
  p : A.D.P
  rep : A.w.rep⁻¹ = p.val * j B.w.rep⁻¹
  radical : ∀ v : B.D.N, j v ∈ A.D.N
  ι : B.w.domain → A.w.domain
  quotient : ∀ v : B.D.N, ι (Quotient.mk _ v) =
    Quotient.mk _ (⟨j v, radical v⟩ : A.D.N)
  matchLine : A.C.MatchesWeyl B.C ι A.c B.c
  levi : B.D.M →* A.D.M
  continuous : Continuous levi
  equivariant : ∀ m u v, e (u ⊗ₜ[ℂ] B.π m v) =
    A.π (levi m) (e (u ⊗ₜ[ℂ] v))
  extension : ∀ u v, A.extension (A.correction p (e (u ⊗ₜ[ℂ] v))) =
    e (u ⊗ₜ[ℂ] B.extension v)

namespace StageView

set_option maxHeartbeats 1850000
set_option backward.isDefEq.respectTransparency.types false

variable {G H : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [SecondCountableTopology G] [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {J : Type u} [Group J] [TopologicalSpace J] [LocallyCompactSpace J] [NonarchimedeanGroup J]
    {P : Inducing.{g,r} G} {Q : Inducing.{g,r} H}
    [CompactSpace (Induction.LeftQuotient Q.P)] {ρ : SmoothRep.{0,u,r} ℂ J}
    (X : StageView P (ρ.representation.comp (⊤ : Subgroup J).subtype)
      (twist Q.half.toMonoidHom Q.levi.representation))

/-- The second direct factor in the outer Levi. -/
def moving : H →* X.L where
  toFun y := X.θ.symm (1,y)
  map_one' := map_one X.θ.symm
  map_mul' y z := by rw [← map_mul]; simp

/-- The second factor embedded in the full group. -/
abbrev ambientMoving : H →* G := X.L.subtype.comp X.moving

variable {a : Module.End ℂ P.Sec} {b : Module.End ℂ Q.Sec}
    (A : ArthurAction.{g,r,max g r} G a) (B : ArthurAction.{g,r,max g r} H b)

/-- Identify the inducing carriers by the given changes of coordinates and the
product model of the inner induction. -/
def insertion (α : X.V ≃ₗ[ℂ] A.V) (β : Q.levi ≃ₗ[ℂ] B.V) :
    ρ ⊗[ℂ] B.V ≃ₗ[ℂ] A.V :=
  (β.symm.lTensor ρ).trans (X.product.carrier.symm.trans α)

/-- Coordinates for the two inductions in a product model. -/
structure RegularFactor where
  outer : A.D.P ≤ X.Q
  weight : ∀ y, X.parabolic.half (X.moving y) = 1
  α : X.V ≃ₗ[ℂ] A.V
  β : Q.levi ≃ₗ[ℂ] B.V
  direct : ∀ f x, A.value x f = α ((X.bridge f).1.1 x)
  inner : ∀ f y, B.value y f = β (f.1.1 y)
  geometry : A.Restriction B X.ambientMoving (X.insertion A B α β)

end StageView

/-- The inner reflection is the identity on the outer GL carrier tensored
with the corresponding reflection of the moving group. -/
def ArthurInnerStatement : Prop :=
  ∀ {G H : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [SecondCountableTopology G] [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {J : Type u} [Group J] [TopologicalSpace J] [LocallyCompactSpace J] [NonarchimedeanGroup J]
    {P : Inducing.{g,r} G} {Q : Inducing.{g,r} H}
    [CompactSpace (Induction.LeftQuotient Q.P)] {ρ : SmoothRep.{0,u,r} ℂ J}
    {X : StageView P (ρ.representation.comp (⊤ : Subgroup J).subtype)
      (twist Q.half.toMonoidHom Q.levi.representation)}
    {a : Module.End ℂ P.Sec} {b : Module.End ℂ Q.Sec}
    {A : ArthurAction.{g,r,max g r} G a} {B : ArthurAction.{g,r,max g r} H b},
    (∀ y f, b (Q.act y f) = Q.act y (b f)) → X.RegularFactor A B →
    ∀ f x, X.firstTop ρ.property (a f) x = TensorProduct.map LinearMap.id b (X.firstTop ρ.property f x)

end Langlands.Endoscopy.CoTempered
