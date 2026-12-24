# Fixed torus points with prescribed simple-root values

The module `Langlands.Endoscopy.Cover.PinnedFixedTorusLift` transfers the lattice statement
`RootPairing.exists_invariant_character_of_simple` (module
`Langlands.LinearAlgebra.RootPairingInvariantCharacter`) to the torus of a complex split pinning.

## Declarations

- `SplitPinning.Iso.rootDatumAut (θ : p.Iso p) : RootPairing.Aut p.rootDatum`: the automorphism
  of the root datum of `p` induced by a pinned automorphism `θ`. Its weight map is
  `characterLattice.congr θ.torusIso`, its (contravariant) coweight map is the inverse of
  `cocharacterLattice.congr θ.torusIso`, and its permutation of the roots is `θ.indexEquiv`.
  Compatibility with the pairing follows from the first component of `p.isRootDatum`, which
  identifies the pairing of `p.rootDatum` with `latticePairing`, and from `latticePairing_congr`;
  compatibility with roots and coroots is `θ.root_eq` and `θ.coroot_eq`. The simp lemmas
  `rootDatumAut_weightMap_apply` and `rootDatumAut_indexEquiv` record the weight map and the
  permutation.
- `SplitPinning.exists_fixed_torusPoint_of_simple`: for a split pinning `p` of a group scheme over
  `ℂ`, a set `A` of pinned automorphisms of `p`, and a torus point `t₀` with
  `characterValues t₀ (α_{θ.indexEquiv a}) = characterValues t₀ (α_a)` for all `θ ∈ A` and all
  simple `a`, there is a torus point `t₁` with
  `rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom) t₁ = t₁` for every `θ ∈ A` and
  `characterValues t₁ (α_a) = characterValues t₀ (α_a)` for every simple `a`.

## Proof of `exists_fixed_torusPoint_of_simple`

The values of `t₀` on the roots are units, so they define `c : p.rootIndex → ℂˣ`; the hypothesis
says that `c` is constant along the permutations of the simple roots induced by `A`. The images of
the members of `A` under `rootDatumAut` preserve the simple roots (`SplitPinning.Iso.simple_iff`),
so `RootPairing.exists_invariant_character_of_simple` gives a character `t` of the character
lattice, invariant under every `characterLattice.congr θ.torusIso` with `θ ∈ A`, that agrees with
`c` on the simple roots. The torus point `t₁` is
`PinnedDualGroup.pointOfWeight p.isSplitTorus LinearMap.id t`, whose character values are those of
`t` (`PinnedDualGroup.characterValues_pointOfWeight`). By `characterValues_map_groupHom`, the
values of the image of `t₁` under `θ` are the values of `t` on `θ.torusIso.hom ≫ χ`, which is
`(characterLattice.congr θ.torusIso).symm χ`; invariance of `t` makes them equal to the values of
`t₁`, and `IsSplitTorus.eq_of_characterValues_eq` gives that the image is `t₁`.
