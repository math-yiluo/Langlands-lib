import Langlands.GroupScheme.Reductive.StarAction

/-! # Realization of Galois-equivariant based root-datum isomorphisms by quasi-split groups -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- Let `E` be a separable closure of `k`, and let `d` and `d'` be Galois pinning data of affine
`k`-group schemes `G` and `G'` of locally finite type over `k`, with tori defined over `k`.
Suppose that the ordinary Galois action of every `σ : E ≃ₐ[k] E` on the root datum of `d`
preserves its chosen base, so that `G` is quasi-split and `d.torus` lies in a Borel subgroup
defined over `k`. Then every isomorphism `f` of the root data of `d` and `d'` that carries the
base of `d` onto the base of `d'` and intertwines the two Galois actions is induced by an
isomorphism `e : G ≅ G'` over `k`: `e` carries `d.torus` onto `d'.torus` through an isomorphism
`τ` of `k`-tori whose map on the cocharacters of the base changes to `E` is the inverse of the
contravariant coweight map of `f`. -/
def QuasiSplitPinnedRealizationStatement : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] [IsSepClosure k E]
    (G G' : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom G'.X.hom] [LocallyOfFiniteType G'.X.hom]
    (d : GaloisPinningData k E G) (d' : GaloisPinningData k E G'),
    (∀ σ : E ≃ₐ[k] E, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut) →
    ∀ f : RootPairing.Equiv d.toSplitPinning.rootDatum d'.toSplitPinning.rootDatum,
      (∀ a, a ∈ d.toSplitPinning.base.support ↔ f.indexEquiv a ∈ d'.toSplitPinning.base.support) →
      (∀ σ : E ≃ₐ[k] E,
        RootPairing.Equiv.comp f (d.galoisAction σ) =
          RootPairing.Equiv.comp (d'.galoisAction σ) f) →
      ∃ (e : G ≅ G') (τ : d.torus ≅ d'.torus),
        d.inclusion ≫ e.hom = CommGroupScheme.groupHom τ.hom ≫ d'.inclusion ∧
        (cocharacterLattice.congr
            ((CommGroupScheme.baseChange (algebraBaseMap k E)).mapIso τ)).toIntLinearEquiv =
          f.coweightEquiv.symm

end Langlands.GroupScheme
