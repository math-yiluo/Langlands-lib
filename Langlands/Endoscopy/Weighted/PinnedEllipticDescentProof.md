# Common elliptic parameters for the pinned families: the proof

`Langlands.Endoscopy.Weighted.pinnedEllipticDescent` proves
[`PinnedEllipticDescentStatement`](PinnedEllipticDescent.md) for every
characteristic-zero nonarchimedean local field $k$, finite group $\Gamma$,
based data $D$, $K$, $B$ and Euclidean space $E$. It is the combination, in
J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3,
pp. 159–170 through (20) (`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`), of the
two changes of variables with the coefficient comparison, carried out for the
complete pinned families. The proof contains no new group, lattice or
real-space computation: it applies seven statements and keeps the data they
produce aligned.

## The conditional theorem

`pinnedEllipticDescent_of` derives the statement for $k,\Gamma,D,K,B,E$ from

- `RootFamilyGeometryStatement D K B Γ E`: the centre geometry `F.Geometry`
  and the completeness and finiteness `F.Indices` of a family `F`;
- `RootFamilyCentralizersStatement D K B Γ E`: for a geometry `g`, the
  projected roots, the matching of roots, nonstandard centralizers `N` on
  `F.geometry g` with directions `S.r` and the original diagrams, and the Levi
  centralizer spaces `LeviCentralizerSpaces F.diagram S.a` with their roots;
- `PinnedRootFamilyStatement k Γ D K B E`: the fixed centres `p.Centers` of
  the pinnings;
- `PinnedRootCoversStatement k Γ D K B E`: at each common index `x`, the cover
  data `Q x` are `Compatible` and satisfy `LieDiagram`;
- `RootFamilySelectionStatement D K B Γ E`: from `BaseLevis`, a proof of
  `Ready` and, for every Levi transfer of the selected diagram, the isogeny in
  the original root table and the two prescribed actions;
- `EllipticDescentStatement D K B Γ E Λ` for every `Λ : Type`, applied to the
  index type `S.Bar` of the barred Levis;

and it uses the theorem `ellipticCenterGeometry`, which proves
`EllipticCenterGeometryStatement`.

`pinnedEllipticDescent k Γ D K B E` applies it to the theorems proving these
six statements: `rootFamilyGeometry D K B Γ E` (module
`RootFamilyGeometryProof`), `rootFamilyCentralizers D K B Γ E`
(`RootFamilyCentralizersProof`), `pinnedRootFamily k Γ D K B E`
(`PinnedRootFamilyProof`), `pinnedRootCovers k Γ D K B E`
(`PinnedRootCoversProof`), `rootFamilySelection D K B Γ E`
(`RootFamilySelectionProof`) and `ellipticDescent D K B Γ E Λ`
(`EllipticDescentProof`) at the universe levels `u, 0, 0`.

## The construction of `Descent`

Fix the unramified quotient `π`, the root base `S`, the family `F`, the
pinnings `p` and covers `Q` with `Adapted Q`.

1. `RootFamilyGeometryStatement` gives `g : F.Geometry` and the indices.
   `RootFamilyCentralizersStatement` at `g` gives the fields `projected`,
   `matching`, the centralizers `N` with `directions`, `original`, `barRoots`
   and `epsRoots`, and the spaces `U` with `roots`. The real map
   `(F.geometry g).a` is by definition `S.a`, so `U` is a
   `LeviCentralizerSpaces F.diagram (F.geometry g).a`.
2. `ellipticCenterGeometry` applied to `F.diagram`, `F.geometry g` and `U`
   gives `F.diagram.Compatible` and `F.diagram.CenterProduct`. Here
   `F.diagram` is an `EllipticDiagram` whose index type `S.Bar` and epsilon
   types `S.Eps q` lie in `Type`, so the universe levels of `Λ` and of the
   epsilon types are `0`.
3. `PinnedRootCoversStatement` gives, at each common index `x`, the proof
   `compatible x` of `(Q x).Compatible` and the field `lie`. The cover
   `(Q x).covers (compatible x)` satisfies `BaseLevis` by `Adapted Q`, so
   `RootFamilySelectionStatement` gives a proof `ready x` of `Ready` together
   with its conclusion for all Levi transfers of the selected diagram
   `((Q x).covers (compatible x)).selected g N (ready x)`.
4. `EllipticDescentStatement` for the index type `S.Bar`, applied to
   `F.diagram`, `F.geometry g`, `N` and these selected diagrams, gives the
   bijectivity of `eJ`, the surjectivity of `eI`, the fibre cardinalities,
   both splitting criteria, the surjections of the projections, the equality
   of the two Jacobians, and a family `P` of fixed centre diagrams with
   `Realizes` and `Coefficients` at each `x`. The splitting criteria use
   `F.diagram.aR`, which is by definition `S.aR`. Together with the indices,
   compatibility and the centre product they form `Parameters F`.
5. The last clause of `Coefficients` at `x` gives a Levi transfer `W x` of the
   selected diagram, coroot data `c x` with
   `(c x).u`, `(c x).v`, `(c x).e₁`, `(c x).e₂` equal to the charts of the
   selected diagram, and `DescentCoefficientInputs (c x) (P x) d`. The
   conclusion of `RootFamilySelectionStatement` is specialized to this very
   `W x`, which gives the fields `isogeny`, `first` and `second`.

The remaining identifications hold by definition: the selected diagram keeps
the chart `(F.left x).chart.u`, the map `(Q x).C.h.toAddEquiv`, the relabelled
torus maps `((Q x).covers (compatible x)).maps`, whose second map is
`(Q x).T.e₂`, the root table `(Q x).table`, and the actions
`(Q x).first.onDatum` and `(Q x).second.onDatum`. Hence the fields `charts`,
`isogeny`, `first` and `second` are exactly the conclusions above, and
`centers` is `PinnedRootFamilyStatement` applied to `p`.
