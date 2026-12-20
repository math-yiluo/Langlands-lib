# The selected diagram in the initial Levi coordinates: proof

This module proves `RootFamilySelectionStatement` (module
`Langlands.Endoscopy.Weighted.RootFamilySelection`) as the theorem
`rootFamilySelection D K B Γ E`. The statement formalizes the change of torus
coordinates for the nonstandard pair in J.-L. Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §6.3 (`waldspurger-2009-twisted-weighted-fl`). The
Lean proof below shows that, at a common index, the covers in the initial
coordinates satisfy every `Ready` condition. It then shows that every
`DiagramLeviTransfer` of the selected diagram gives an isogeny of the original
table with the original actions.

## Imported results

- `torusLeviChart` (`TorusLeviChartProof`) proves `TorusLeviChartStatement`.
  In the chart of the selected epsilon Levi it identifies the image of a
  subspace of real directions under the coordinate map.
- `torusDirections_dualNeutral` (`EllipticLiftCentersProof`) and `realDualTorus`
  (`RealDualTorusProof`) relate the neutral component of a character-cut
  subgroup of the dual torus to its real directions.
- `pinnedFixedCentre_eq_latticeAnnihilator` (`PlacedFixedCenterProof`) writes the
  pinned fixed centre as a lattice annihilator. `leviCenterProduct`
  (`LeviCenterProductProof`) shows that the fixed centre of a Levi is cut out by
  characters.
- `diagramActions` (`DiagramActionsProof`) proves `DiagramActionsStatement`,
  which transports the two group actions to the root table.

## General lemmas

- `forall_dualNeutral_iff`: for a subgroup `T` of the dual torus cut out by
  characters, an integral cocharacter `y` is trivial on the neutral component
  `dualNeutral D T` exactly when every real direction of `T` vanishes at `y`.
  The forward direction rewrites the directions with
  `torusDirections_dualNeutral (realDualTorus D D)`. The converse uses the
  description of the neutral component in `realDualTorus D D`.
- `isTorusKernel_pinnedFixedCentre`: the pinned fixed centre is cut out by
  characters, by `pinnedFixedCentre_eq_latticeAnnihilator`.
- `forall_mem_map_iff`: a condition holds on the image `p.map f` of a submodule
  exactly when it holds at `f z` for each `z ∈ p`.

## The real directions in the epsilon chart

`EllipticRootFamily.map_aR_r` proves that the base space `S.aR` maps under `S.r`
onto the real directions of the pinned fixed centre of `S.Mε`. Since `S.h` is
surjective, `S.aR.map S.h` equals the real directions of the fixed group of
`S.Mε` (`Submodule.map_comap_eq_of_surjective`). Applying `torusLeviChart` to the
chart of the selected epsilon Levi, with the coordinate identity
`S.coordinates`, then gives the equality.

## The `Ready` conditions

The lemmas in `EllipticRootFamily.Covers` derive the fields of `Ready` from a
cover `P` together with `hB : P.BaseLevis`, the geometry `g`, the nonstandard
centralizers `N` and `hr : N.r = S.r`.

- **Quotient.** `maps_quotient` composes `P.quotient` with the chart identity
  `(F.left x).chart.common`.
- **Coroot images.** `maps_e₁_coroot` and `e₂_coroot` rewrite the coroot images
  through the matchings `P.coroot₁` and `P.coroot₂`. Since the index maps
  `P.C.firstIndex` and `P.C.secondIndex` are surjective, they give `cover₁` and
  `cover₂`.
- **First Levi set.** `firstLevi_eq` rewrites `F.diagram.aR.map N.r` with `hr`
  and `map_aR_r`. With `hB.first` and `forall_dualNeutral_iff` it then shows
  that the first Levi set is the set of indices whose coroot image is a coroot
  of `S.Mε`. The fields `levi` and `chamber` follow from `hB.levi` and
  `hB.chamber`. Together with the surjectivity of `P.C.firstIndex`, the same
  identification gives `levi₁`.
- **Second Levi set.** `secondLevi_iff` evaluates `N.r z` on the image of `y`
  through `S.coordinates`, `P.projection` and `maps_π_apply`. The real
  directions of the fixed group of the barred Levi are obtained from those of
  `S.aR` by restriction along `S.i` and `S.j`; this uses `g.base`,
  `S.restrictR` and `(F.bar _).restrictR`. The fixed group is cut out by
  characters (`leviCenterProduct`), so `forall_dualNeutral_iff` turns the
  vanishing of the real directions into the triviality condition of
  `hB.second`. This yields `levi₂`.
- **Barred Levi.** `barredLevi` expresses `P.v₀` through the inverse chart of
  the induced barred group and its `common` identity, then applies `P.barred`.
- **Actions.** `actionL` is the chart's equivariance. `actionH` passes to the
  initial endoscopic Levi through the induced chart, uses its equivariance and
  then `hB.action`. `action₁` and `action₂` come from `P.star₁` with the chart's
  equivariance and from `P.star₂` under `P.C.h`. `actions` applies
  `diagramActions` to the actions of the two selected groups, composed with the
  inclusions of based automorphisms.

`Covers.ready` assembles these fields into `P.Ready g N`.

## The isogeny

`Covers.isDiagramIsogeny` shows that an isogeny of the relabelled table
`P.roots` is an isogeny of the original table `P.table`. The `push` and `pull`
conditions are the same for both tables. For the rational projection identity,
the first cover map of `P.maps` is the chart isomorphism `U` composed with the
original first cover map. After rational base change, `U` is injective, so the
identity for `P.roots` gives the identity for `P.table`.

## The theorem

`rootFamilySelection` returns `P.ready hB g N hr`. For each `DiagramLeviTransfer`
`W` of the selected diagram, it returns `P.isDiagramIsogeny W.compatible`
together with `W.firstAction` and `W.secondAction`, which state that the two
actions are the input actions `P.first` and `P.second`.
