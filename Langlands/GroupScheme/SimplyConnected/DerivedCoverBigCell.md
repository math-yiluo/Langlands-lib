# The big cell of a split reductive group in the root maps of its simply connected cover

The module `Langlands.GroupScheme.SimplyConnected.DerivedCoverBigCell` writes
the big cell of a split connected reductive group \(G\) over a field \(k\) in
the root parametrizations of the simply connected cover of its derived
group, and proves that the big-cell map is an open immersion
(`isOpenImmersion_cellMap`). All declarations are in the namespace
`Langlands.GroupScheme.SplitPinning.DerivedCoverPinning`.

## Setting

`p : SplitPinning G` is a split pinning of \(G\) with maximal torus \(T\).
\(C\xrightarrow{\pi}D\xrightarrow{d}G\) is the simply connected cover of the
derived group followed by its inclusion (`IsSimplyConnectedDerivedCover d π`),
`q : p.DerivedCoverPinning d π h` is a compatible split pinning of \(C\), and
`M` is a Chevalley model of the root datum of `q`.

## Root maps

- `rootMap q M a`: the map \(\mathbb G_a\to G\) given by the Chevalley root
  parametrization of the root \(a\) of \(C\) followed by \(C\to D\to G\).
- `rootMap_isTorusEquivariant`: it is equivariant for the torus of \(G\)
  acting through the root of \(G\) matched with \(a\)
  (`SplitPinning.derivedCoverRootEquivariance`).
- `rootMap_represents`: it represents the whole root subgroup of \(G\) for
  that root. The map is finite: the Chevalley parametrization is a closed
  immersion, \(\pi\) is a central isogeny, hence finite, and \(d\) is a closed
  immersion. A finite equivariant map from \(\mathbb G_a\) whose weight is a
  root without higher multiples is a monomorphism
  (`HomImage.mono_of_noHigherRoots`). A monic equivariant map then represents
  the root subgroup (`VectorGroup.IsTorusEquivariant.represents_root`).

## The cocharacter \(2\rho^\vee\)

- `cellCocharacter q`: `BasedBorelExponent.positiveCorootSum` for \(C\),
  pushed to the torus of \(G\).
- `latticePairing_cellCocharacter`: the root of \(G\) matched with \(a\) pairs
  with this cocharacter to \(2\operatorname{ht}(a)\). The comparison
  `q.root_eq` transports the pairing to \(C\), so
  `BasedBorelExponent.pairing_root_positiveCorootSum` computes its value.
- `relativeRoots_eq_range`, `isGenericCocharacter_cellCocharacter`: every root
  of \(G\) comes from a root of \(C\), and none pairs to \(0\), so the
  cocharacter is generic. The positive roots of \(G\) for this cocharacter
  are those matched with positive roots of \(C\).

## The cell

- `cellObj k T m n`: the scheme
  \(\mathbb G_a^m\times T\times\mathbb G_a^n\) over \(\operatorname{Spec}k\),
  for a commutative group scheme \(T\).
- `cellNeg`, `cellTorus`, `cellPos`: the coordinates of a point of the cell,
  compatible with base change (`cellNeg_comp`, `cellPos_comp`,
  `cellTorus_comp`).
- `cellCoords_bijective`, `cellCoords_bijective'`: on points over any test
  object, the cell is the product of its three coordinates. This is the form
  that the big-cell criterion uses.

## The big-cell map

For enumerations `neg : Fin m ≃ {negative roots}` and
`pos : Fin n ≃ {positive roots}` of the roots of \(C\):

- `cellMap q M neg pos`: the map
  \((v,t,w)\mapsto\prod_rx_{\mathrm{neg}(r)}(v_r)\cdot t\cdot\prod_rx_{\mathrm{pos}(r)}(w_r)\)
  from the cell to \(G\), with \(x_a=\) `rootMap q M a` and the ordered
  products `LocalSplitCell.orderedProduct`.
- `isOpenImmersion_cellMap`: `cellMap` is an open immersion. This is
  `SplitBigCell.isOpenImmersion_of_points` for the generic cocharacter
  `cellCocharacter`. The two enumerations list exactly the roots of \(G\)
  negative and positive on it (the private lemmas `range_neg`, `range_pos`).
  Each root map represents its root subgroup (`rootMap_represents`), and the
  cell has the product property `cellCoords_bijective'`.

## Origin

The big cell \(U^-\times T\times U^+\to G\) of a split reductive group over a
field is an open immersion: J. S. Milne, *Algebraic Groups* (Cambridge,
2017), Theorem 21.84 (printed page 451, PDF page 467), the source that
`Langlands.GroupScheme.Reductive.SplitBigCellField` follows. This module
supplies the inputs of that theorem when the root groups of \(G\) are
parametrized through the Chevalley model of the simply connected cover.
Taking local-field points gives the big-cell coordinates in the proof of
`LocalSplitCover.CoverTopologyStatement`, whose root elements come from the
Steinberg group of \(C\).
[Cover topology proof](../../Covering/BrylinskiDeligne/LocalSplitCoverTopology.md)
