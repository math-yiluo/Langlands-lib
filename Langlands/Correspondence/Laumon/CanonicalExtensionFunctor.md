# The canonical extension as a functor

Module `Langlands.Correspondence.Laumon.CanonicalExtensionFunctor`, namespace
`Langlands.Henniart.Laumon`.

Laumon (1987), Théorème (2.2.2.2), p. 157, after Katz (1986), constructs for a representation `V`
of the local Galois group at an end of `𝔾_m` its *canonical extension*, a lisse sheaf on `𝔾_m`
tame at the opposite end whose restriction to the punctured end trait is `V`, and records that the
construction is functorial in `V`. The proof of (2.5.6), printed p. 169, uses this functoriality.
The module `CanonicalExtension` constructs the canonical extension of a single representation
along a retraction `r` (`canonicalExtension`) and of a single intertwiner
(`canonicalExtensionMap`); this module assembles them into a functor and proves that restriction
to the punctured end trait inverts it.

## Contents

- `gmEndStalkEquiv_gmStalkMap`: the identification `gmEndStalkEquiv` of the stalk at
  `gmEndPoint k e` with the stalk of the restriction to the punctured end trait is natural in
  morphisms of lisse sheaves on `𝔾_m`, the restriction of a morphism being
  `gmEndRestrictionMap` (module `FourierEndFunctors`, which also defines the restriction functor
  `gmEndRestriction k ℓ e`).
- `isLadicContinuous_endMonodromy`: the monodromy representation of a lisse sheaf on the punctured
  end trait is continuous.
- `endMonodromyMap` (with `endMonodromyMap_apply`, `endMonodromyMap_id`, `endMonodromyMap_comp`):
  the intertwiner of monodromy representations induced by a morphism of lisse sheaves on the
  punctured end trait; `lisseStalkMap_endField_id`, `lisseStalkMap_endField_comp`,
  `gmStalkMap_id`, `gmStalkMap_comp` are the functoriality of the stalk maps.
- `canonicalExtensionMap_id`, `canonicalExtensionMap_comp`: for a continuous homomorphism
  `r : π₁(𝔾_m, gmEndPoint k e) → Gal(endGenericClosure k / endField k)`, the canonical extension
  of intertwiners preserves identities and composites.
- `canonicalExtensionFunctor k ℓ e r hr`: the functor sending a lisse sheaf `V` on the punctured
  end trait to the canonical extension of its monodromy representation, and a morphism to the
  canonical extension of the induced intertwiner (`canonicalExtensionFunctor_obj`).
- `canonicalExtensionStalkEquiv_restriction_naturality`, `canonicalExtensionRestrictionEquiv` and
  `canonicalExtensionRestrictionEquiv_naturality`: if `r` retracts the local monodromy map
  (`r (gmLocalMonodromy k e σ) = σ`), the monodromy of the restriction of the canonical extension
  of `V` is identified with the monodromy of `V`, naturally in `V`.
- `natIsoOfMonodromyEquiv`: two functors to lisse sheaves on the punctured end trait whose
  monodromy representations are identified, naturally for the stalk maps, are naturally
  isomorphic.
- `canonicalExtensionRestrictionIso`: `canonicalExtensionFunctor k ℓ e r hr ⋙ gmEndRestriction k ℓ e
  ≅ 𝟭 _` when `r` retracts the local monodromy map.
- `isTameLisseAt_canonicalExtensionFunctor_obj`: if `r` is trivial on the kernel of the quotient
  classifying the covers tame at the opposite end, every value of the functor is tame there.
- `exists_canonicalExtensionFunctor`: over a finite field `k`, for every end `e` there is a functor
  `Φ` from lisse sheaves on the punctured end trait to lisse sheaves on `𝔾_m` with
  `Φ ⋙ gmEndRestriction k ℓ e ≅ 𝟭 _` and every `Φ.obj V` tame at `e.opposite`.

## Proof

Functoriality. `canonicalExtensionMap` is characterised by its effect on stalks at
`gmEndPoint k e` (`eq_canonicalExtensionMap`, module `CanonicalExtensionProperties`): a morphism of
canonical extensions whose stalk map is the given intertwiner, read through
`canonicalExtensionStalkEquiv`, is the canonical extension of that intertwiner. The identity and a
composite of canonical extensions have the stalk maps of the identity and of the composite
intertwiner (`gmStalkMap_id`, `gmStalkMap_comp`, `canonicalExtensionStalkEquiv_gmStalkMap`), so
they are the canonical extensions of the identity and of the composite. The intertwiners
`endMonodromyMap` respect identities and composites because the stalk functor does.

Restriction inverts the functor. For each `V`, `localMonodromyEquivOfStalkEquiv` (module
`GmEndMonodromy`) turns the stalk identification `canonicalExtensionStalkEquiv` and
its compatibility with monodromy into an equivalence of the monodromy representation of the
restriction of the canonical extension with that of `V`; this uses `r (gmLocalMonodromy k e σ) = σ`.
Naturality in `V` is checked on stalk vectors: a vector of the stalk of the restriction is the
image under `gmEndStalkEquiv` of a vector of the stalk at `gmEndPoint k e`, and there the
naturality of `gmEndStalkEquiv` and `canonicalExtensionStalkEquiv_gmStalkMap` give it. The
monodromy functor of the punctured end trait is full (`fieldMonodromyFunctor_full`, since the
Galois group maps onto the automorphisms of the fibre functor by `fieldGaloisToAut_isHomeomorph`)
and faithful (`fieldMonodromyFunctor_faithful`), so these equivalences come from isomorphisms of
lisse sheaves, natural in `V` (`natIsoOfMonodromyEquiv`).

Existence over a finite field. `katzGabberRetraction` (module `KatzGabberRetractionProof`) gives a
continuous retraction `r` of the local monodromy map trivial on the kernel of the tame quotient at
the opposite end. Tameness of the values is `canonicalExtension_isTameLisseAt`.

The proof of `canonicalExtensionRestrictionEquiv_naturality` raises the heartbeat bound to
1000000: identifying the stalk of the restriction of the canonical extension with the codomain of
`gmEndStalkEquiv` is a definitional unfolding that exceeds the default bound.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), Théorème (2.2.2.2), p. 157, and (2.5.6), p. 169.
- N. Katz, *Local-to-global extensions of representations of fundamental groups*, Ann. Inst.
  Fourier 36(4) (1986), Corollary (1.4.11), p. 83, and Theorem (1.5.6), p. 85.
