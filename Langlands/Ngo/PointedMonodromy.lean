import Langlands.Ngo.ToralTwistWeyl
import Langlands.GroupScheme.Torus.LatticeGalois
import Mathlib.FieldTheory.IsSepClosed

/-! # Pointed monodromy of the twisted Weyl cover -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

universe u v w z

section FieldPoint

variable {S : Scheme.{u}} {F : Type u} [Field F] (r : Spec (CommRingCat.of F) ⟶ S)

/-- A field point after extension of scalars, considered as a test scheme over `S`. -/
abbrev geometricTest (Ω : Type u) [Field Ω] [Algebra F Ω] : Over S :=
  Over.mk (algebraBaseMap F Ω ≫ r)

/-- Projection from the geometric test to the original field point. -/
def geometricProjection (Ω : Type u) [Field Ω] [Algebra F Ω] : geometricTest r Ω ⟶ Over.mk r :=
  Over.homMk (algebraBaseMap F Ω) rfl

/-- Precomposition by this arrow acts on geometric points by `σ`. -/
def geometricGalois {Ω : Type u} [Field Ω] [Algebra F Ω] (σ : Ω ≃ₐ[F] Ω) :
    geometricTest r Ω ⟶ geometricTest r Ω :=
  Over.homMk (galoisBaseMap F Ω σ) (by
    change galoisBaseMap F Ω σ ≫ algebraBaseMap F Ω ≫ r = algebraBaseMap F Ω ≫ r
    rw [← Category.assoc, galoisBaseMap_over])

end FieldPoint

attribute [local instance] finite_weylGroup

/-- The Galois translates of the frame and the lift determine the outer and Weyl
components, respectively. The Weyl scheme acts on the left. -/
def ToralTwist.Weyl.IsPointedMonodromy {D : Type v} [Group D] {S : Scheme.{u}}
    {ρ : EtaleRightTorsor S D} {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X]
    {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y] {P : RootDatum I X Y}
    {f : S ⟶ Spec (CommRingCat.of R)} {a : D →* P.Aut} {A : ToralTwist f ρ a} (W : A.Weyl)
    {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] (r : Spec (CommRingCat.of F) ⟶ S)
    (s : ρ.F.obj (op (geometricTest r Ω))) (x : geometricTest r Ω ⟶ A.space.bundle)
    (π : (Ω ≃ₐ[F] Ω) →* P.weylGroup ⋊[weylAction a] D) : Prop :=
  ∀ σ, ρ.F.map (geometricGalois r σ).op s =
      ρ.act s (LocallyConstant.const (geometricTest r Ω).left (π σ).right) ∧
    geometricGalois r σ ≫ x = W.action.act
      (W.chart s (ConstantFinite.point (geometricTest r Ω) (π σ).left⁻¹)) x

/-- Geometric frames and lifts exist, and the lifts above a regular point form a
simply transitive Weyl set in each frame. -/
def PointedOrbitStatement {k : Type u} [Field k] {X : Type u} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] {P : RootDatum I X Y} [P.IsReduced] (b : P.Base)
    {D : Type v} [Group D] {S : Scheme.{u}} {ρ : EtaleRightTorsor S D}
    {f : S ⟶ Spec (CommRingCat.of k)} {a : D →* P.Aut} {A : ToralTwist f ρ a} (W : A.Weyl)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (r : Spec (CommRingCat.of Ω) ⟶ S)
    (c : Over.mk r ⟶ A.base.bundle) : Prop :=
  GoodCharacteristic k b → c.left ⁻¹ᵁ A.regular = ⊤ →
  Nonempty (ρ.F.obj (op (Over.mk r))) ∧
  (∃ x : Over.mk r ⟶ A.space.bundle, x ≫ A.cover = c) ∧
  ∀ (s : ρ.F.obj (op (Over.mk r))) (x y : Over.mk r ⟶ A.space.bundle),
    x ≫ A.cover = c → y ≫ A.cover = c →
    ∃! w : P.weylGroup, W.action.act (W.chart s (ConstantFinite.point (Over.mk r) w)) x = y

/-- The pointed monodromy homomorphism of a regular field point exists uniquely
for each geometric frame and lift. -/
def PointedMonodromyStatement {k : Type u} [Field k] {X : Type u} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] {P : RootDatum I X Y} [P.IsReduced] (b : P.Base)
    {D : Type v} [Group D] {S : Scheme.{u}} {ρ : EtaleRightTorsor S D}
    {f : S ⟶ Spec (CommRingCat.of k)} {a : D →* P.Aut} {A : ToralTwist f ρ a} (W : A.Weyl)
    {F : Type u} [Field F] (r : Spec (CommRingCat.of F) ⟶ S) (c : Over.mk r ⟶ A.base.bundle)
    (Ω : Type u) [Field Ω] [Algebra F Ω] [IsSepClosed Ω] : Prop :=
  GoodCharacteristic k b → c.left ⁻¹ᵁ A.regular = ⊤ →
  ∀ (s : ρ.F.obj (op (geometricTest r Ω))) (x : geometricTest r Ω ⟶ A.space.bundle),
    x ≫ A.cover = geometricProjection r Ω ≫ c →
    ∃! π, W.IsPointedMonodromy r s x π

end Langlands.Ngo
