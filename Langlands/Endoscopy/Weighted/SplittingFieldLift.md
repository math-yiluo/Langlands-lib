# Enlarging the splitting field of a Galois pinning

The module `Langlands.Endoscopy.Weighted.SplittingFieldLift` moves a Galois
pinning of a group `G` over `F`, split over a field `K`, to a larger field `L`
of a tower `F → K → L`, and compares the two root data with their Galois and
star actions.

## Lifting along a tower

For a tower `F → K → L` (with `L` algebraic over `K`) and a pinning
`P : GaloisPinningData F K G`:

- `square P` says that the base change of the torus inclusion along `F → L`
  agrees with its base change along `F → K → L` under the tower isomorphisms
  `torusTowerIso` and `groupTowerIso`.
- `lift P : GaloisPinningData F L G` keeps the torus and its inclusion over `F`
  and takes the base change to `L` of the split pinning of `P`. It is built
  with `ScalarPinning.transport` through the two tower isomorphisms and
  `square P`.
- `datum P : P.rootDatum.Equiv (lift P).rootDatum` is the composite of the
  base-change equivalence of root data and the transport through the torus
  tower isomorphism. `datum_weightMap` shows (by `rfl`) that on characters it
  is the extension of characters `StarActionFiniteStage.towerCharacterOf`, and
  `datum_indexEquiv` that it keeps root indices.
- `mem_base_support_iff` says that it keeps the simple roots.

## Galois and star actions

Let `σ ∈ Aut(K/F)` and `τ ∈ Aut(L/F)` agree on `K`, that is
`τ (algebraMap K L x) = algebraMap K L (σ x)`.

- `baseMap_comm` is the corresponding commuting square of the maps of spectra.
- `datum_galoisRepresentation` says that the extension of characters
  intertwines the Galois representations of `σ` and `τ` on characters; it is
  `StarActionFiniteStage.towerCharacterOf_transport` applied to that square.
- `datum_galoisAction` and `datum_comp_galoisAction` state the same for the
  Galois actions on the root data (`P.galoisAction σ` and
  `(lift P).galoisAction τ`), using
  `StarActionIndependence.galoisAction_weightMap_apply` and
  `StarActionIndependence.equiv_ext_of_weightMap`.
- `datum_comp_starAction` says that the equivalence intertwines the star
  actions on the based root data, by
  `StarActionFiniteStage.starAction_comp_of_weightMap_of_fields`.

## The separable closure

Given an isomorphism `φ : SeparableClosure F ≃ₐ[F] K`, the field `K` becomes a
subfield of the separable closure through `φ.symm` (`fieldAlgebra`), with the
scalar tower `fieldTower` and algebraicity `fieldAlgebraic`. Then:

- `sepPin φ P : GaloisPinningData F (SeparableClosure F) G` is `lift P` for
  this tower;
- `sepDatum φ P` is the corresponding root datum equivalence;
- `sepDatum_comp_galoisAction` and `sepDatum_comp_starAction` say that the
  Galois and star actions of `τ ∈ Aut(F^sep/F)` correspond to those of the
  conjugate automorphism `(φ.symm.trans τ).trans φ` of `K`.

These are formal consequences of the base-change constructions of split
pinnings and root data; they encode the fact that the root datum of a
quasi-split group with its Galois action does not depend on the choice of a
splitting field.
