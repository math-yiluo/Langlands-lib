import Langlands.Ngo.Local.InertiaWeylCriterion
import Langlands.GroupScheme.Torus.DiagonalizablePower

/-! # Transport of the image on coinvariants and its diagonalizable dual -/

noncomputable section

namespace Langlands.Ngo.Local

open CategoryTheory _root_.AlgebraicGeometry Representation
open Langlands.GroupScheme.Diagonalizable

universe t u v

/-- Restrict an equivariant map to a subgroup acting on both lattices. -/
def restrictInertiaMap {G : Type t} [Group G] {M N : Type u}
    [AddCommGroup M] [AddCommGroup N] {ρ : Representation ℤ G M} {τ : Representation ℤ G N}
    (f : ρ.IntertwiningMap τ) (S : Subgroup G) :
    Representation.IntertwiningMap (ρ.comp S.subtype) (τ.comp S.subtype) where
  __ := f.toLinearMap
  isIntertwining' s := f.isIntertwining' s.val

/-- The dual of the image on coinvariants is a natural closed subgroup.
For a normal inertia subgroup the ambient action descends through the quotient
on the image lattice and the immersion is equivariant. -/
def InertiaImageTransportStatement : Prop :=
  ∀ {I : Type t} [Group I] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (ρ : Representation ℤ I M) (τ : Representation ℤ I N) (f : ρ.IntertwiningMap τ)
    (R : CommRingCat.{u}),
    (let q := inertiaImageProjection f
     IsClosedImmersion (restrictMap R q).hom.hom.left ∧
      ∀ {J : Type v} [Group J] {M' N' : Type u} [AddCommGroup M'] [AddCommGroup N']
        (ρ' : Representation ℤ J M') (τ' : Representation ℤ J N') (f' : ρ'.IntertwiningMap τ')
        (δ : I →* J) (α : M →+ M') (β : N →+ N')
        (_ : ∀ i n, β (τ i n) = τ' (δ i) (β n)) (_ : ∀ m, β (f m) = f' (α m)),
        let q' := inertiaImageProjection f'
        ∃! h : inertiaImage f →+ inertiaImage f', h.comp q = q'.comp α ∧
          restrictMap R h ≫ restrictMap R q = restrictMap R q' ≫ restrictMap R α) ∧
    (∀ (S : Subgroup I) [S.Normal],
      let q := inertiaImageProjection (restrictInertiaMap f S)
      ∃! ξ : Representation ℤ (I ⧸ S) (inertiaImage (restrictInertiaMap f S)),
        ∀ g : I, (∀ m, ξ (QuotientGroup.mk g) (q m) = q (ρ g m)) ∧
          restrictMap R (ξ (QuotientGroup.mk g)).toAddMonoidHom ≫ restrictMap R q =
            restrictMap R q ≫ restrictMap R (ρ g).toAddMonoidHom)

end Langlands.Ngo.Local
