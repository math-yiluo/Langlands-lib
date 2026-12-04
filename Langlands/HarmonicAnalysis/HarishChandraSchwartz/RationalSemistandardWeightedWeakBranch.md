# The finite smooth weighted term at a compact Weyl branch

`exists_weightedWeakBranchOfSection` produces the finite smooth coefficient family of one common-Levi summand of the weighted weak term, starting from a smooth orbit section on a Weyl conjugate Levi.

## Setting

The ambient group `G` is connected reductive over a nonarchimedean local field `F`, and `i` is a maximal split torus of `G`. The statement takes:

- semistandard spectral indices `p` and `q` with cocharacter presentations `rp` and `rq`, and Levi models `m` of `p` and `m'` of `q`; write `ξ` for the presenting cocharacter of `q`;
- an irreducible admissible representation `π` of the Levi of `p` and orbit packet data `Q` for `rp` and `π`; these contain the compact open subgroup `K` of the packet, the Iwasawa factorizations of `G(F)` through `K` for the parabolic of `rp` and for its opposite, the relative root reflections and central split-torus characters, and the opposite continuations of the source packet;
- the inclusion of the centralizer of `i` in the Levi of `p`, and a compact lift `n` into `K` of a relative Weyl transporter from `p` to `q`; write `g` for the corresponding point of `G(F)` and `πg` for the Weyl conjugate of `π`, a representation of the Levi of `q`;
- a generic cocharacter `ν` of `i` such that the minimal standard parabolic of `ν` and `K` form an Iwasawa pair; `d'` denotes the compact data at `q` built from this minimal Iwasawa pair;
- a normal subgroup `Z` of the centre of the Levi of `p`, with a measurable and Borel structure on the quotient by `Z` and a Haar measure on it, and square integrability of `π` modulo `Z` for that measure;
- a Levi normalization `L` of the dynamic inducing object `B` of `πg` for `ξ`: `B` is irreducible and square integrable modulo the transported split centre, with an inversion-invariant Haar measure on the quotient;
- common-Levi splitting of `K` for the cocharacter `χg` (the presenting cocharacter of `p` conjugated by `g`) and for `ξ`, and preservation of `K` by the Levi projections of the parabolic of `ξ` and of its opposite;
- a smooth orbit section `Y` of the normalized inductions in the orbit of `πg`, at the compact data `d'` and the Levi model `m'`.

## Statement

Write `ev` for evaluation at the identity in the compact picture for the parabolic of `ξ` on `B`, and `ev'` for evaluation at the identity in the compact picture for the opposite parabolic on the smooth dual of `B`. For a point `w` of the circle torus of `m'`, the dynamic compact section of `Y` at `w` is the fixed dynamic chart of `rq` applied to the compact restriction of `Y` at the representative with circle coordinates `w`, and `κ w` is the corresponding unitary unramified parameter of the Levi of `ξ`. For a unitary unramified character `z` of the Levi model `m`, `θ z` is its Weyl conjugate for `m'` and `coord z` the circle coordinates of `θ z`. The density at `z` is the source orbit density of `Q` at the discrete-series class of the twist of `π` by `z`, and the mass is the Plancherel density constant of the packet, the real number `∏ γ(M_α|M)²` of Waldspurger V.2 for `i`, the presenting cocharacter of `p` and `K`.

The theorem states that there exist canonical opposite scalar data `P` for `ξ` on the smooth dual of `B` (with the relative root reflections and central characters of `Q`, the compact `K`, and the Iwasawa factorizations through `K` for the parabolic of `ξ` and for its opposite obtained from the minimal Iwasawa pair), a dense open set `U` of unitary unramified characters of the Levi of `ξ`, and a finite smooth family `V` on the circle torus of `m'` with values in the coefficient tensors of `B` (a finite sum of fixed tensors, each multiplied by a scalar function on the finite product of circles that is infinitely differentiable after pullback to real-angle coordinates), such that for every unitary unramified character `z` of `m` with `κ (coord z)` in `U`:

- the inverse of the unitary parameter `κ (coord z)` lies in the regular region of the forward continuation of `P`;
- the density at `z` times the image of the dynamic compact section at `coord z` under `ev ⊗ (ev' ∘ A)`, where `A` is the forward continued operator of `P` at that inverse parameter, equals the mass times `V (coord z)`.

## Proof

The scalar comparison for the Weyl branch gives `P`, the regularity of the reciprocal of its scalar on all unitary characters, and the identity expressing the source density at `z` as the mass times the value of that reciprocal scalar at the inverse of the restriction of the Weyl conjugate character. The unitary parameter `κ` is the inverse of the dynamic unitary coordinates of the Levi of `ξ`, so it is continuous and its character evaluations are smooth functions on the finite product of circles (infinitely differentiable after pullback to real-angle coordinates). The finite smooth weighted evaluation of opposite branches, applied to the finite smooth family of dynamic compact sections of `Y`, gives `U` and `V` with the formula weighted by the reciprocal scalar. The two descriptions of the parameter agree because the circle coordinates of `m'` are a group isomorphism, and the scalars combine by `(a * b) • x = a • (b • x)`.

This is the smooth coefficient family of one common-Levi summand in Waldspurger Corollary V.2.3 and VI.3. [La formule de Plancherel pour les groupes p-adiques](https://doi.org/10.1017/S1474748003000082)
