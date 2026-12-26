# Ordinary transfer tensors on the geometric height domain

The ordinary transfer of Arthur, *A stable trace formula I*, §4, is applied to
tensors of local tests at a finite set \(V\) of places, with one joint test
on the whole archimedean product (`Endoscopy.Global.PlaceTests.At V`). The
geometric side of the stabilization works instead with functions on the
height domain \(G_V^Z\) of a K-group
(`Stabilization.Geometric.GeometricTests.hecke`). This module compares the
two models. The comparison is internal to the Library: both spaces model
the same tests, and the module makes the passage between them explicit.

## Labels and evaluation

`LocalLabels B G` records, for a family `B` of local test data and a global
K-group `G`, a label map from the local component indices of `G` at each
place to the component indices of `B`, and a homomorphism of point groups
on each component. `ofLevels Lv ζ` is the identity choice for the tests
`Lv.tests ζ` built from levels `Lv : TransferLevels G` on `G` itself; the
source of a transfer setup `T` uses `source T = ofLevels T.sourceLevels ζ`.
`finiteIndex_eq` shows that a finite local index equals the designated one.
Indeed, changing just this index gives a tuple realized by a global index by
`GlobalKGroup.components`. The infinite localizations already determine the
global index by `oneToOne`, so the change was trivial. At infinity there
can be several labels. `target T` gives full point maps only under
`Subsingleton T.aux.H.Index`, using `subsingleton_localIndex` and the
identity at the designated index (`target_point_self`). For a general
family `RealizedTarget` includes the designated tests as a summand.

For a point \(x\) of \(G_V\) on the component tuple \(j\), with \(V\)
containing every infinite place, `pointEval` is the product functional on
the blocks: `joint` evaluates the joint archimedean test at the labels
\((j_w)\) and the points \((x_w)\) for the infinite places \(w\), and
`block` evaluates the local test at each finite place \(p\in V\). On an
elementary tensor (`pointEval_tprod`, `geometric_tprod`)
\[
  f(x) \;=\; f_\infty\bigl((j_w)_w\bigr)\bigl((x_w)_w\bigr)\,
  \prod_{p\in V\ \text{finite}} f_p(j_p)(x_p).
\]
`points` is this function on the disjoint union \(G_V\) of the components;
`geometric` is its restriction to the height domain `Z.Domain V` of a
central torus \(Z\) (`geometric_apply`).

## Central character and compact finiteness

`prod_blocks` and `prod_places` split a finite product over the blocks, or
over the places of \(V\), into the archimedean part and the finite places.

`pointEval_central` proves, for the tests `Lv.tests ζ`, that translation
by the image of \(z\in Z_V\) under `Z.embedAt V j` multiplies the
evaluation by \(\zeta_V(z)^{-1}\), where \(\zeta_V\) is
`ζ.onPlaces V`: the joint test contributes the product of the inverse local
characters at the infinite places, and each finite block contributes its
inverse local character (`LocalTestData.eval_central`).

`ArchCompatible harch Lv K` asks that the chosen maximal compact subgroups
`K.group j` of the height domain (a `GeometricTests.ArchCompact`) have
archimedean coordinates in the levels `Lv.K (inl w) (j w)`. Under this
condition `finiteType_tprod` proves the two-sided compact finiteness
`K.FiniteType` of a realized elementary tensor: the elements of `K.group j`
are trivial at the finite places (`ArchCompact.infinity`), so the
translates factor through the two-sided translates of the joint test by
its level, which span a finite-dimensional space.

## Statements

The three statements below are stated for the tests `Lv.tests ζ` on an
arbitrary global K-group `G` with central torus `Z`, levels `Lv`, any
character `ζ` of `Z` and finite set `V`, for every proof `harch` that `V`
contains the infinite places. They apply to the source of a transfer
setup and to the tests built from levels on the full auxiliary family.
`RealizedTarget` uses them to study the image of the designated summand.

- `SmoothStatement F G Z ζ Lv V`: every realized elementary tensor
  satisfies `GeometricTests.SmoothOnDomain`: near each point it is a
  smooth function of finitely many archimedean matrix coefficients
  (`GeometricTests.ArchEntry`). The joint archimedean test is smooth in the
  sense of plots (`InfiniteData.smooth`), so this includes the passage from
  plot smoothness to coordinate smoothness.
- `CompactSupportStatement F G Z ζ Lv V`: if every central element
  `Z.embedAt V j z` lies in the height domain, every realized elementary
  tensor satisfies `GeometricTests.CompactSupportMod`: the closure of its
  support lies in the central translates of one compact subset of the
  height domain. This includes the comparison of the height restriction
  with the local supports modulo the local centres.
- `LiftStatement F G Z ζ Lv V`: under the same condition on the centre and
  for every `K` with `ArchCompatible harch Lv K`, the space of
  `GeometricTests.hecke ζ V harch hZ K` is contained in the range of
  `geometric`. This is the lifting of geometric Hecke tests to tensors,
  including the extension of a function from the height domain.

This module states these three results and does not prove them.

## Realization map

`geometric_mem` proves from `SmoothStatement` and `CompactSupportStatement`
that `geometric` maps every tensor into the space of
`GeometricTests.hecke ζ V harch hZ K`, for `K` compatible with the levels.
By induction on tensors it suffices to treat elementary tensors; there the
four defining conditions are `pointEval_central`, the two statements and
`finiteType_tprod`. `toHecke` is the resulting complex linear map,
`toHecke_apply` its values, and `toHecke_surjective` proves its
surjectivity from `LiftStatement`.
