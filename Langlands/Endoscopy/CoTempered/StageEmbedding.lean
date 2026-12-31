import Langlands.Endoscopy.CoTempered.ArthurInner

/-! # The summand inclusion by induction in stages -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining
open scoped TensorProduct

universe g r u

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

namespace Inducing

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The action including the half modulus. -/
abbrev covariance (P : Inducing.{g,r} G) := twist P.half.toMonoidHom P.levi.representation

/-- Linear evaluation of a smooth section. -/
def atPoint (P : Inducing.{g,r} G) (x : G) : P.Sec →ₗ[ℂ] P.levi where
  toFun f := f.1.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Inducing

namespace StageView

variable {G H : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [SecondCountableTopology G] [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {J : Type u} [Group J] [TopologicalSpace J] [LocallyCompactSpace J] [NonarchimedeanGroup J]
    {P O : Inducing.{g,r} G} {Q : Inducing.{g,r} H}
    [CompactSpace (Induction.LeftQuotient Q.P)] {ρ : SmoothRep.{0,u,r} ℂ J}
    {τ : SmoothRep.{0,g,r} ℂ H}
    (X : StageView P (ρ.representation.comp (⊤ : Subgroup J).subtype)
      (twist Q.half.toMonoidHom Q.levi.representation))

def directValue (f : P.Sec) (x : G) : X.V := (X.bridge f).1.1 x

/-- A pointwise identification of the refined model with the direct induction
and a trivial outer half modulus on the moving factor. -/
structure Coordinates where
  weight : ∀ y : H, X.parabolic.half (X.moving (Q := Q) (ρ := ρ) y) = 1
  α : X.V ≃ₗ[ℂ] P.levi
  direct : ∀ (f : P.Sec) (x : G), P.atPoint x f = α (X.directValue (Q := Q) (ρ := ρ) f x)

namespace Coordinates

variable {X} (C : X.Coordinates) (e : τ.representation.IntertwiningMap Q.act)
    (δ : O.levi ≃ₗ[ℂ] ρ ⊗[ℂ] τ)

/-- Insert the intermediate representation into the inner induction and
read that section at the identity. -/
def read : O.levi →ₗ[ℂ] P.levi :=
  C.α.toLinearMap ∘ₗ X.product.carrier.symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (Q.atPoint 1 ∘ₗ e.toLinearMap) ∘ₗ δ.toLinearMap

/-- Parabolic covariance on inducing vectors and the action of the moving
factor in the outer induction. -/
structure Compatible : Prop where
  nested : P.P ≤ O.P
  covariance : ∀ p : P.P, ∀ v, C.read e δ (O.covariance ⟨p,nested p.property⟩ v) =
    P.covariance p (C.read e δ v)
  moving : ∀ y : H, X.ambientMoving y ∈ O.P
  action : ∀ y : H, ∀ v, δ (O.covariance ⟨X.ambientMoving y,moving y⟩ v) =
    TensorProduct.map LinearMap.id (τ.representation y) (δ v)

end Coordinates
end StageView

/-- The inclusion reads the inducing vectors pointwise and becomes the tensor
of the identity with the summand embedding in the staged model. -/
def StageEmbeddingStatement : Prop :=
  ∀ {G H : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [SecondCountableTopology G] [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {J : Type u} [Group J] [TopologicalSpace J] [LocallyCompactSpace J] [NonarchimedeanGroup J]
    {P O : Inducing.{g,r} G} {Q : Inducing.{g,r} H}
    [CompactSpace (Induction.LeftQuotient Q.P)] {ρ : SmoothRep.{0,u,r} ℂ J}
    {τ : SmoothRep.{0,g,r} ℂ H}
    {X : StageView P (ρ.representation.comp (⊤ : Subgroup J).subtype)
      (twist Q.half.toMonoidHom Q.levi.representation)}
    {C : X.Coordinates} {e : τ.representation.IntertwiningMap Q.act}
    {δ : O.levi ≃ₗ[ℂ] ρ ⊗[ℂ] τ},
    C.Compatible e δ → Function.Injective e →
    ∃ i : O.act.IntertwiningMap P.act, Function.Injective i ∧
      (∀ f x, (i f).1.1 x = C.read e δ (f.1.1 x)) ∧
      ∀ f x, X.firstTop ρ.property (i f) x =
        TensorProduct.map LinearMap.id e.toLinearMap (δ (f.1.1 x))

end Langlands.Endoscopy.CoTempered
