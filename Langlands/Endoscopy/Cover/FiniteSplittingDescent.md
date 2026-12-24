# Descent to a finite Galois splitting field

`Langlands.Endoscopy.Cover.finiteSplittingDescent` proves
[`FiniteSplittingDescentStatement`](FiniteDescent.md). Let `F ⊆ E ⊆ K` be a tower
with `E/F` finite Galois and `K/F` Galois. Suppose that the commutative group scheme
`T` over `F` becomes a split torus over `E`. The proof compares the two lattices
of `T` over `E` and `K`, then the roots and auxiliary data for a maximal torus
`i : T → G` of a connected reductive group over `F`.

## Scalar extension and root data

`FiniteSplitting.extendX` extends a character of `T_E` to `(T_E)_K` and pulls it
back along the tower isomorphism `T_K ≅ (T_E)_K`. The first step is an equivalence
because `T_E` is split. The resulting map is `characterExtension`.
`FiniteSplitting.extendY` uses `cocharacterLattice.towerExtension` and its
bijectivity for a split intermediate torus. Write `eX` and `eY` for these
additive equivalences. `cocharacterLattice.pairing_towerExtension` gives

\[
  \langle e_X\alpha,e_Y\nu\rangle_K=\langle\alpha,\nu\rangle_E.
\]

The two `extendX_galois` and `extendY_galois` identities follow from
`characterLattice.towerExtension_restrictNormal` and
`cocharacterLattice.towerExtension_galois`. Applying them to `q(w)` gives the
action identities in `IsPairingTransport` for every group homomorphism `q`
into `Aut(K/F)`.

`reference_data` uses `maximalTorusBaseChange` and `rootDatumExistence` to obtain
one root datum `QE` of the given inclusion over `E`. It extends that datum by
`IsRootDatumOf.baseChange`, then uses `IsRootDatumOf.torusTransport` along the
inverse tower isomorphisms of torus and group. Their compatibility with `i`
follows from `baseChange_map_eq_groupTowerIso`. In the resulting datum `QK`
the root and coroot at each index are the images of those in `QE`. The two
root ranges are the respective root sets by `IsRootDatumOf`. Finiteness from
`roots_baseChange_finite` and injectivity of `eX` therefore give the stated
equivalence for membership in `rootFinset`.

For **any** supplied datum `PK` over `K`, `descend_actual` takes its image under
`RootPairing.map` using the inverse lattice isomorphisms and the identity on
indices. To see why this is a datum of the given inclusion over `E`,
`match_indices` compares `PK` with `QK`. Their common root range gives an
index bijection, even for index types in different universes. The finite image
of the normalizer on the character lattice (`splitTorusWeylImageFinite`)
allows `IsRootDatumOf.rootIndexEquiv_coroot` to identify the coroots too.
Pulling both equalities back gives the roots and coroots of `QE` at the
corresponding indices. The pairing is the actual lattice pairing by the formula
above. Thus the reflection formula agrees with that for `QE`, and `of_reindex`
uses its normalizing points over `E`.

`reduced_iff` transports linear independence of each pair of roots and equality
up to sign. `base_exists` maps a base by `SplitExistence.rootPairingMapEquiv`.
Its support is the image of the original support under the identity.

## Fixed units, χ-data and a-data

The field argument works for any additive equivalence intertwining the two
Galois actions and matching the two root sets. Let `j : Eˣ → Kˣ` be the unit
map. Equivariance and injectivity identify the stabilizers of `α` and of
`{α, −α}` upstairs with the inverse images of the respective stabilizers
downstairs. Since `AlgEquiv.restrictNormalHom_surjective` lifts every
`F`-automorphism of `E` to `K`, `fixed_iff` shows that `x` satisfies either
fixed-unit condition exactly when `j(x)` satisfies its counterpart.

Conversely, every unit fixed by the stabilizer of `eX α` is fixed by
`Aut(K/E)`. This is the key step in `lift_unit`. The extension `K/E` is
Galois, so `InfiniteGalois.mem_range_algebraMap_iff_fixed` puts its value in
`E`. The value is nonzero, hence gives a unit of `E` fixed by the stabilizer
of `α`. This also applies to a unit fixed by the stabilizer of the signed pair.

An automorphism sending `α` to `−α` lifts, and any such automorphism upstairs
restricts to one downstairs. This proves `symmetric_iff`. In `norm_iff`, a
witness `x = y τ(y)` with `y` fixed by the root stabilizer extends by lifting
`τ`. In the reverse direction `lift_unit` descends `y`, and injectivity of the
field embedding reflects the product equality.

`chi_iff` now compares the four clauses of `IsChiDatum` in
[`TransferFactor.Toral`](../TransferFactor/Toral.md). Multiplication,
conjugation and negation commute with restriction. The symmetric-root clause
uses the signed-pair fixed units and the norm equivalence, so the same sign
is prescribed on both sides. Only values on the indicated fixed units enter.

For `IsADatum`, equivariance puts `a(eX α)` in the root fixed units whenever
`α` is a root. `descend_a` chooses a preimage for each such value. Away from
the roots the choice is unconstrained, with `1` available as a witness.
`rootFinset_isGaloisRootSet` gives stability under conjugation and negation,
so both equations can be checked on roots after applying the injective
embedding into `K`.
