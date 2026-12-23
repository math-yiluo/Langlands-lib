# Lengths of the two Jacquet restrictions of the Aubert dual

`Langlands.Representation.Aubert.General.RationalJacquetLength`

Let `G` be a connected reductive group over a nonarchimedean local field `k`,
with maximal split torus `i`, generic cocharacter `ν` and simple roots `S`. For
`K ⊆ S` let `P_K = M_K U_K` be the standard parabolic subgroup of `G(k)`. For a
standard cocharacter `ζ` of `K` let `Q_{K,ζ} = M_K Ū_ζ` be the opposite
parabolic subgroup. Let `L_K` be the standard Levi scheme of `K`; its rational
points are identified with `M_K` by `leviRationalPointHomeomorph i ν K`. Write
`D_G = rationalAubertFunctor hG i ν hi hν` and `D_{L_K}` for the Aubert functor
of `L_K` with its torus `leviAubertTorus`. `ℓ` is composition length
(`repLength`).

AGIKMS, Theorem B.2.3 (Appendix B, pp. 158–159), states that the Aubert
functor turns opposite Jacquet restriction into standard Jacquet restriction:
`D_{M} ∘ r_{P̄} ≅ r_P ∘ D_G`. The Library builds a comparison map
`D_{L_K}(r_{Q_{K,ζ}} A) → r_{P_K}(D_G A)` (`rationalAubertFaceApp`), and
`rationalAubertFaceIso` makes it an isomorphism once both sides have the same
length at every irreducible. This module supplies that equality of lengths.

## Main results

> **`rationalAubertFace_length`.** Assume `RationalAubertExactStatement`: each
> Aubert functor is exact on finite length and sends irreducibles to
> irreducibles. Assume also that for every `K' ⊆ S`, every standard cocharacter
> `ζ'` of `K'` and every irreducible `X`, there is a surjective intertwiner
> `D_{L_{K'}}(r_{Q_{K',ζ'}} X) → r_{P_{K'}}(D_G X)` (the Library's
> `rationalAubertFace_exists` provides one). Then for irreducible `X`:
> `ℓ(D_{L_K}(r_{Q_{K,ζ}} X)) = ℓ(r_{P_K}(D_G X))`, both sides taken on `L_K(k)`.

> **`rationalAubertFaceIsoOfExact`.** Assume `RationalAubertExactStatement`. Let
> `A` be of finite length and lie in the support category of a subset `I`
> (`rationalAubertSupport`). Then `rationalAubertFaceIso` gives the isomorphism
> `D_{L_K}(r_{Q_{K,ζ}} A) ≅ r_{P_K}(D_G A)`. Its length hypothesis is discharged
> by `rationalAubertFace_length`, and the surjections that this needs come from
> `rationalAubertFace_exists`.

Supporting results:

- `SmoothRep.repLength_pullback` and `SmoothRep.repLength_pullbackFunctor_obj`:
  pullback along a continuous group isomorphism preserves length, because it
  gives an order isomorphism of subrepresentation lattices.
- `SmoothRep.repLength_eq_of_iso`: isomorphic representations have the same
  length.
- `SmoothRep.repLength_le_of_surjective`: a surjective intertwiner does not
  increase length (`Module.length_le_of_surjective`).
- `Aubert.General.repLength_conjugationFunctor_obj`: transport along conjugation
  preserves length.
- `exists_oppositeJacquet_repLength`: given `K` and a standard cocharacter `ζ`
  of `K`, there are a subset `K*` (the associated subset
  `associatedSubset cs K` of the canonical Coxeter system) and a standard
  cocharacter `ζ*` of `K*` with `ℓ(r_{Q_{K,ζ}} X) = ℓ(r_{P_{K*}} X)` and
  `ℓ(r_{Q_{K*,ζ*}} X) = ℓ(r_{P_K} X)` for every `X`. Conjugation by a lift of
  the longest representative `longestRep cs K` carries `M_K` to `M_{K*}` and
  `Ū_ζ` to `U_{K*}` (`associatedOpposite_mem_of_pointRootSigns`). The normalized
  Jacquet modules then correspond by `jacquetConjugationIsoApp`. The second
  equality is the first one applied to `K*`, using
  `associatedSubset_involutive`.
- `aubertFaceSource_repLength`: for finite-length `Y`,
  `ℓ(D_{L_K}(r_{Q_{K,ζ}} Y)) = ℓ(r_{Q_{K,ζ}} Y)`. The Jacquet module has finite
  length (`canonicalOppositeJacquet_preservesFiniteLength`), and the Levi Aubert
  functor preserves length on finite length (`rationalAubertFunctor_length`).
- `aubertFaceTarget_repLength`: transport to `L_K(k)` keeps the length of
  `r_{P_K} Y`.

## Proof of `rationalAubertFace_length`

Let `X` be irreducible. Then `D_G X` is irreducible, and `D_G(D_G X) ≅ X`
(`rationalAubertSquare_of_irreducible`). Take `K*` and `ζ*` from
`exists_oppositeJacquet_repLength`. The surjection hypothesis gives two
inequalities: at `(K, ζ, X)`,
`ℓ(r_{P_K}(D_G X)) ≤ ℓ(D_{L_K}(r_{Q_{K,ζ}} X))`; at `(K*, ζ*, D_G X)`,
`ℓ(r_{P_{K*}}(D_G D_G X)) ≤ ℓ(D_{L_{K*}}(r_{Q_{K*,ζ*}} D_G X))`. The second gives
the reverse of the first:

```
ℓ(D_{L_K}(r_{Q_{K,ζ}} X)) = ℓ(r_{Q_{K,ζ}} X) = ℓ(r_{P_{K*}} X)
  = ℓ(r_{P_{K*}}(D_G D_G X)) ≤ ℓ(D_{L_{K*}}(r_{Q_{K*,ζ*}} D_G X))
  = ℓ(r_{Q_{K*,ζ*}} D_G X) = ℓ(r_{P_K}(D_G X)).
```

So the two lengths are equal.

## Sources

- AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
  groups*, arXiv:2410.13504v3, Appendix B, Theorem B.2.3, pp. 158–159.
