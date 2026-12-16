import Langlands.Ngo.ToralTwistWeyl

/-! # Regular functions invariant under the twisted Weyl group -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open CategoryTheory.CartesianMonoidalCategory

namespace Langlands.Ngo

universe u v w z

variable {D : Type v} [Group D] {S T U : Scheme.{u}} {ρ : EtaleRightTorsor S D}
  {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {I : Type w} {Y : Type z}
  [AddCommGroup Y] {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of R)}
  {a : D →* P.Aut} [Finite I] {A : ToralTwist f ρ a}

namespace ToralTwist.Weyl

variable (W : A.Weyl) (g : T ⟶ S)

/-- Functions on the Cartan over `T` whose pullbacks along the action and projection
agree on the product of the group scheme and the Cartan over `T`. -/
def invariants : Subring Γ(((Over.pullback g).obj A.space.bundle).left, ⊤) :=
  RingHom.eqLocus ((Over.pullback g).map W.action.hom).left.appTop.hom
    ((Over.pullback g).map (snd W.group.X A.space.bundle)).left.appTop.hom

theorem cover_mem_invariants (x : Γ(((Over.pullback g).obj A.base.bundle).left, ⊤)) :
    ((Over.pullback g).map A.cover).left.appTop.hom x ∈ W.invariants g := by
  have e : (Over.pullback g).map W.action.hom ≫ (Over.pullback g).map A.cover =
      (Over.pullback g).map (snd W.group.X A.space.bundle) ≫ (Over.pullback g).map A.cover := by
    rw [← Functor.map_comp, W.invariant, Functor.map_comp]
  exact congrArg (fun p => p.left.appTop.hom x) e

/-- The comparison homomorphism from functions on the quotient to invariants. -/
def quotientMap : Γ(((Over.pullback g).obj A.base.bundle).left, ⊤) →+* W.invariants g :=
  ((Over.pullback g).map A.cover).left.appTop.hom.codRestrict _ (W.cover_mem_invariants g)

open Limits in
/-- The map on the total space induced by a further change of base. -/
def changeBase (b : U ⟶ T) (V : Over S) :
    ((Over.pullback (b ≫ g)).obj V).left ⟶ ((Over.pullback g).obj V).left :=
  pullback.lift (pullback.fst V.hom (b ≫ g)) (pullback.snd V.hom (b ≫ g) ≫ b)
    (by rw [Category.assoc, pullback.condition])

open Limits in
set_option backward.isDefEq.respectTransparency false in
theorem changeBase_naturality (b : U ⟶ T) {V Z : Over S} (p : V ⟶ Z) :
    changeBase g b V ≫ ((Over.pullback g).map p).left =
      ((Over.pullback (b ≫ g)).map p).left ≫ changeBase g b Z := by
  have fst_eq {T' : Scheme.{u}} (g' : T' ⟶ S) :
      ((Over.pullback g').map p).left ≫ pullback.fst Z.hom g' =
        pullback.fst V.hom g' ≫ p.left := pullback.lift_fst ..
  have snd_eq {T' : Scheme.{u}} (g' : T' ⟶ S) :
      ((Over.pullback g').map p).left ≫ pullback.snd Z.hom g' =
        pullback.snd V.hom g' := pullback.lift_snd ..
  apply pullback.hom_ext
  · simp only [changeBase, Category.assoc, fst_eq, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [changeBase, Category.assoc, snd_eq, pullback.lift_snd]
    rw [← Category.assoc, snd_eq]

/-- Restriction of invariant functions along a further change of base. -/
def restrict (b : U ⟶ T) : W.invariants g →+* W.invariants (b ≫ g) :=
  ((changeBase g b A.space.bundle).appTop.hom.comp (W.invariants g).subtype).codRestrict _ (by
    intro x
    have h := x.property
    unfold invariants at h ⊢
    rw [RingHom.mem_eqLocus] at h ⊢
    refine (congrArg (fun p => p.appTop.hom x.val)
      (changeBase_naturality g b W.action.hom)).symm.trans ?_
    refine Eq.trans ?_ (congrArg (fun p => p.appTop.hom x.val)
      (changeBase_naturality g b (snd W.group.X A.space.bundle)))
    exact congrArg (changeBase g b _).appTop.hom h)

theorem quotientMap_naturality (b : U ⟶ T)
    (x : Γ(((Over.pullback g).obj A.base.bundle).left, ⊤)) :
    W.restrict g b (W.quotientMap g x) =
      W.quotientMap (b ≫ g) ((changeBase g b A.base.bundle).appTop.hom x) :=
  Subtype.ext (congrArg (fun p => p.appTop.hom x) (changeBase_naturality g b A.cover))

end ToralTwist.Weyl

/-- The toral quotient after twisting is the invariant quotient universally. -/
def ToralTwistInvariantsStatement : Prop :=
  ∀ (k : Type u) [Field k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum I X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → ∀ {S : Scheme.{u}} (f : S ⟶ Spec (CommRingCat.of k))
      {D : Type v} [Group D] (ρ : EtaleRightTorsor S D) (a : D →* P.Aut) (A : ToralTwist f ρ a)
      (W : A.Weyl) {T : Scheme.{u}} (g : T ⟶ S), Function.Bijective (W.quotientMap g)

end Langlands.Ngo
