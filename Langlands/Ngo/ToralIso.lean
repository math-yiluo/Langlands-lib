import Langlands.Ngo.ToralWeylEquiv
import Langlands.Ngo.ToralQuotient

/-! # Transport of polynomial functions and the invariant quotient -/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u v v' w w' z z'
namespace Langlands.Ngo

variable (k : Type u) [CommRing k] {ι : Type v} {ι' : Type v'} {Y : Type z} {Y' : Type z'}
  [AddCommGroup Y] [AddCommGroup Y']

section Algebra
variable {X : Type w} {X' : Type w'} [AddCommGroup X] [AddCommGroup X']
  {P : RootDatum ι X Y} {Q : RootDatum ι' X' Y'} (e : RootPairing.Equiv P Q)

/-- The equivalence on polynomial functions induced by the map of character lattices. -/
def toralAlgebraEquiv : toralAlgebra k X ≃ₐ[k] toralAlgebra k X' :=
  AlgEquiv.ofAlgHom (toralMap k e.weightEquiv.toLinearMap)
    (toralMap k e.weightEquiv.symm.toLinearMap)
    (by apply toralAlgHom_ext; intro x; simp)
    (by apply toralAlgHom_ext; intro x; simp)

@[simp] theorem toralAlgebraEquiv_linear (x : X) :
    toralAlgebraEquiv k e (toralLinear k x) = toralLinear k (e.weightEquiv x) :=
  toralMap_linear k _ x

theorem toralAlgebraEquiv_action (w : P.weylGroup) (a : toralAlgebra k X) :
    toralAlgebraEquiv k e (toralAction k P w a) =
      toralAction k Q (toralWeylEquiv e w) (toralAlgebraEquiv k e a) := by
  have h : (toralAlgebraEquiv k e).toAlgHom.comp (toralAction k P w) =
      (toralAction k Q (toralWeylEquiv e w)).comp (toralAlgebraEquiv k e).toAlgHom := by
    apply toralAlgHom_ext
    intro x
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, toralAction_linear,
      toralAlgebraEquiv_linear, toralWeylEquiv_smul]
  exact AlgHom.congr_fun h a

/-- The equivalence induced on the subalgebras of Weyl invariants. -/
def toralInvariantsEquiv : toralInvariants k P ≃ₐ[k] toralInvariants k Q where
  toFun a := ⟨toralAlgebraEquiv k e a.val, by
    intro w
    obtain ⟨v, rfl⟩ := (toralWeylEquiv e).surjective w
    rw [← toralAlgebraEquiv_action, a.property v]⟩
  invFun b := ⟨(toralAlgebraEquiv k e).symm b.val, by
    intro w
    apply (toralAlgebraEquiv k e).injective
    rw [toralAlgebraEquiv_action, AlgEquiv.apply_symm_apply, b.property]⟩
  left_inv _ := Subtype.ext (AlgEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (AlgEquiv.apply_symm_apply _ _)
  map_mul' _ _ := Subtype.ext (map_mul (toralAlgebraEquiv k e) _ _)
  map_add' _ _ := Subtype.ext (map_add (toralAlgebraEquiv k e) _ _)
  commutes' r := Subtype.ext ((toralAlgebraEquiv k e).commutes r)

@[simp] theorem toralInvariantsEquiv_val (a : toralInvariants k P) :
    (toralInvariantsEquiv k e a).val = toralAlgebraEquiv k e a.val := rfl

end Algebra

variable {X X' : Type u} [AddCommGroup X] [AddCommGroup X']
  {P : RootDatum ι X Y} {Q : RootDatum ι' X' Y'} (e : RootPairing.Equiv P Q)

/-- The contravariant isomorphism of split toral Lie algebras over the base. -/
def toralSpaceIso : toralSpace k X' ≅ toralSpace k X :=
  (algSpec (CommRingCat.of k)).mapIso (CommAlgCat.isoMk (toralAlgebraEquiv k e)).op

/-- The contravariant isomorphism of the split invariant quotients over the base. -/
def toralBaseIso : toralBase k Q ≅ toralBase k P :=
  (algSpec (CommRingCat.of k)).mapIso (CommAlgCat.isoMk (toralInvariantsEquiv k e)).op

end Langlands.Ngo
