# A degenerate Lie coset in an optimal point's lattice

`degenerateLieCosetInOptimalLattice` proves
`DegenerateLieCosetInOptimalLatticeStatement`. Under the supplied building
and Lie filtration hypotheses and with nonempty affine roots, the whole
degenerate coset `X + 𝔤_{x,r+}` lies in `𝔤_{y,s}` for an optimal point `y`
of the reduced building and a real depth `s > r`.

## Proof

`degenerateLieCosetInDeeperLattice` gives containment at a building point
`y₀` and a depth `s > r`. By `exists_smul_apartmentMap`, write `y₀` as
`g • apartmentMap z` for an apartment point `z`. The locally finite
affine-root arrangement gives a chamber whose closure contains `z` by
`exists_regularPoint_closure`.

For each nonempty finite subset of the chamber's `Σ`,
`AffineRootSystem.optimalPointExistence` supplies a rational optimal
point. Its affine-root-system hypothesis is supplied by
`isAffineRootSystemWithRankZero_affineRoots`, and
`two_mem_rationalRootPeriods_affineRoots` supplies a positive rational
period. These choices give the family for
`apartmentOptimalPointDomination`, which uses the nonempty affine-root
hypothesis and gives an inclusion `𝔤_{z,s} ≤ 𝔤_{w,s}` at a chosen point `w`.

The lattice formula `lieFiltrationOnBuilding_smul_apartmentMap` and
`Submodule.map_mono` carry the inclusion under `Ad(g)` to the lattices at
`y₀` and `g • apartmentMap w`. The witnesses `g`, `w`, the chamber and its
chosen subset give optimality in the reduced building. Composing with
the original containment places every member of the coset in this
lattice at the same depth `s > r`.

## Source

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023).
Proposition 13.6.7, printed p. 481 (PDF p. 512), uses Lemma 13.4.4,
printed p. 473 (PDF p. 504), to pass from the deeper lattice to an
optimal point at the same depth. Optimality is Definition 13.4.2,
printed p. 472 (PDF p. 503).
Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`,
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
