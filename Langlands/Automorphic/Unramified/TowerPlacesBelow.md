# Places of the levels of a prime cyclic tower below a place of the top

Module `Langlands.Automorphic.Unramified.TowerPlacesBelow`, namespace
`Langlands.Automorphic.Unramified.PrimeCyclicBaseChangeTower`.

Let `T : PrimeCyclicBaseChangeTower F K` be a prime cyclic tower of number fields
`F = T.level 0 ⊆ T.level 1 ⊆ ⋯ ⊆ T.level (Fin.last T.length) = K` (as intermediate fields of
`K/F`), and let `w` be a finite place of `K`. The module attaches to every level the place below
`w`, shows that a unique place above `v = w ∩ F` stays unique at every step, compares the end
places with `v` and `w` through the endpoint equivalences of the tower, and builds the local
cyclic step of every step of the tower.

## Declarations

- `stepAlgebra_isScalarTower`, `stepAlgebra_isScalarTower_base`: with the inclusion algebra
  `T.stepAlgebra i` of the `i`-th step, `T.level i → T.level (i + 1) → K` and
  `F → T.level i → T.level (i + 1)` are scalar towers (all maps are inclusions of subfields
  of `K`).
- `placeBelow w i := w.under (𝓞 (T.level i))`, the place of the level `i` below `w`.
- `placeBelow_liesOver`: at every step, the place below `w` at the upper level lies over the
  place below `w` at the lower level (`Ideal.under_under`).
- `placeBelow_under`, `residuePrime_placeBelow`: the place of `F` below `placeBelow w i` is
  that below `w`, and the residue characteristic of `placeBelow w i` is that of `w`.
- `placeBelow_unique`: if `w` is the only place of `K` above `v`, then at every step
  `placeBelow w (i + 1)` is the only place of the upper level above `placeBelow w i`. Proof:
  any place `w'` above `placeBelow w i` has a place `W` of `K` above it
  (`exists_place_above`); following the tower down, `W` lies over `v`, so `W = w`, and
  `w' = W ∩ T.level (i + 1) = placeBelow w (i + 1)`.
- `placeBelow_zero`: `placeBelow w 0 = finitePlaceEquiv T.bottomEquiv.toRingEquiv v`, the
  pullback of `v` along the bottom equivalence `T.level 0 ≃ F`.
- `placeBelow_last`: `placeBelow w (Fin.last _) = finitePlaceEquiv T.topEquiv.toRingEquiv w`,
  the pullback of `w` along the top equivalence `T.level (Fin.last _) ≃ K`.
- `levelField w hp i := CompletionPadic.padicFieldAt (placeBelow w i) _`: the completion of the
  level `i` at the place below `w`, packaged as a `p`-adic field over a prime `p` equal to the
  residue characteristic of `w` (`hp : residuePrime w = p`).
- `localStep v w hw hp i`: for `w` the only place above `v`, the cyclic prime-degree step of the
  `i`-th step of the tower, `uniquePlaceStep` of module `UniquePlaceLocalStep` applied to the
  step (Galois, cyclic, of prime degree by `T.primeCyclic_step i`) at the places below `w`.
  `localStep_base` and `localStep_top` state that its base is `levelField w hp i` and its top
  `levelField w hp (i + 1)`, by definition; so the top of one step is the base of the next.
- `localStep_degree`: the degree of the local step is the degree of the step of the tower.

## Provenance

The place comparisons use contraction and transitivity of lying over. Given a prime of
an intermediate field, `exists_place_above` gives its lift to `K`. The unique place in `K`
above `v` then determines its contraction to every level. The local step uses the Galois
property and degree formula for completions at a unique place.
[Local degrees](../../Global/AdelicFunctoriality/LocalDegree.md),
[local cyclic step](UniquePlaceLocalStep.md)

These are the places and local steps at which clause N′ of
`CyclicStrongBaseChangeSupportStatement` is applied to every step of the tower in the proof of
the B6 reduction. The identifications of the local fields with the completions are the
identities. [Support transport](TowerSupportTransport.md)
