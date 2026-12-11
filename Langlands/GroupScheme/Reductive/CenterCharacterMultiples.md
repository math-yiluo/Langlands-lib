# Characters of the centre up to a multiple

For a connected reductive group `G` over a field `k` whose scheme-theoretic centre `Z` is a
torus, this module proves that a positive multiple of every rational character of `Z` is the
restriction of a rational character of `G`. Consequently a point of `Z(k)` whose image in
`G(k)` has unit valuation under every rational character of `G` has unit valuation under every
rational character of `Z`.

## Declarations

- `prodInl_fst`: the first inclusion of a product group scheme followed by the first
  projection is the identity.
- `epi_subgroupProductMap_of_factor`: if the multiplication map `Z₀ × D → G` of two subgroups
  is an epimorphism and `Z₀ → G` factors through `Z → G`, then `Z × D → G` is an epimorphism.
- `epi_subgroupProductMap_center`: for a connected reductive `G`, its scheme-theoretic centre
  and its derived subgroup have epimorphic multiplication map `Z × D → G`.
- `exists_nsmul_eq_characterRestrict_center`: for every rational character `ν` of the centre
  torus `Z` there are `n > 0` and a rational character `χ` of `G` with `n • ν = χ|_Z`.
- `characterValuationKernel_comap_center_le`: for every valuation `v` of `k`, the preimage
  under `Z(k) → G(k)` of the common kernel of `v ∘ χ` over rational characters `χ` of `G` lies
  in the corresponding common kernel for `Z`.

## Proofs

`epi_subgroupProductMap_center` starts from `Langlands.GroupScheme.reductiveCentralDerivedProduct`,
which supplies some central subgroup `Z₀` and some derived subgroup `D₀` with epimorphic
multiplication map. The derived subgroup is unique up to the isomorphism of represented
subgroups, which changes the map by an isomorphism of the second factor, and the central
subgroup `Z₀` factors through the scheme-theoretic centre, so
`epi_subgroupProductMap_of_factor` applies.

For `exists_nsmul_eq_characterRestrict_center`, the central product `Z × D → G` is a central
fppf cover (`isCentralFppfCover_centralProduct`): it is quasi-compact, flat and surjective, and
some `N > 0` kills every point of its kernel. Rational characters descend through such a
homomorphism after multiplication by `N` (`exists_characterRestrict_eq_nsmul_of_fpqc`). Applied to `ν ∘ pr₁`, this gives `χ` on `G`
whose pullback is `N • (ν ∘ pr₁)`; restricting along the first inclusion and using
`prodInl_fst` gives `N • ν = χ|_Z`.

`characterValuationKernel_comap_center_le` follows from
`Langlands.Geometry.Building.comap_characterValuationKernel_le_of_nsmul`: if `n • ν` is a
restricted character then `v(ν(z))^n = v(χ(z)) = 1`, and an element of a linearly ordered
commutative group with a positive power equal to one is one.
