# The Laurent point of a formal disc

A formal disc of a curve `X` over `k`, for a field `K` with a map
`t : Spec K ⟶ Spec k`, is a `K⟦X⟧`-point of the geometric curve `X_K`
(`FormalDisc` in `Langlands/Ngo/Hitchin/Jet.lean`). The fraction field of
`K⟦X⟧` is the field `K((X))` of Laurent series, and the map
`Spec K((X)) ⟶ Spec K⟦X⟧` is the generic point of the disc. This module shows
that on a smooth geometrically connected curve this generic point lies in every
nonempty open of `X_K`, and lifts it to such an open. Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §4.8,
compares the regular centralizer with its Néron model, an isomorphism over the
open `U` over the regular locus. At a disc centred outside `U`, this module
lets one restrict that comparison to the Laurent point of the disc, which lies
in `U`. The statements and their proofs here are internal to the
formalization.

## Declarations

- `FormalDisc.extend_id`: extending a disc `δ` along the identity of `K`
  (`δ.extend (RingHom.id K) spec_id_comp`, from `DiscDominance`) gives the
  disc map `δ.map` itself. Both maps into the fibre product are compared
  through their two projections; on the second one `PowerSeries.map` of the
  identity is the identity.
- `FormalDisc.laurent`: the morphism `Spec K((X)) ⟶ Spec K⟦X⟧` given by the
  algebra map `K⟦X⟧ → K((X))`.
- `FormalDisc.laurent_mem`: suppose `X` is smooth of relative dimension one and
  geometrically connected over `k`. For every nonempty open `V` of `X_K` and
  every point `x` of `Spec K((X))`, the image of `x` under
  `laurent ≫ δ.map` lies in `V`.
- `FormalDisc.laurentLift`: under the same hypotheses, the factorization
  `Spec K((X)) ⟶ V` of `laurent ≫ δ.map` through the open immersion `V.ι`,
  obtained from `IsOpenImmersion.lift`.
- `FormalDisc.laurentLift_ι`: `δ.laurentLift V hV ≫ V.ι = laurent ≫ δ.map`.

## Proof of `laurent_mem`

`FormalDisc.extend_preimage_ne_bot` (in `DiscDominance`) shows that the
preimage of a nonempty open under an extended disc is not empty. Applied to
the identity extension and rewritten with `extend_id`, it shows that
`δ.map ⁻¹ᵁ V` is a nonempty open of `Spec K⟦X⟧`. The map
`Spec K((X)) ⟶ Spec K⟦X⟧` has dense range, since `K⟦X⟧ → K((X))` is injective
(`IsFractionRing.injective`) and `PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical`
applies. So some point `y` of `Spec K((X))` maps into `δ.map ⁻¹ᵁ V`. The
spectrum of a field has a single point, so `x = y`.
