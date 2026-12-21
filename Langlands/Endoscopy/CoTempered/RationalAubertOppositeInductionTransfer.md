# Aubert duality and opposite parabolic induction in a rational realization

`Langlands.Endoscopy.CoTempered.RationalAubertOppositeInductionTransfer` carries the
chart form of AGIKMS Theorem B.2.3(5) (Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix B, p. 159) to a concrete group of points. Theorem
B.2.3(5) says: for a parabolic subgroup `P = MN` with opposite parabolic `P̄`, the Aubert
dual `D_G(i_P σ)` of a normalized parabolic induction is isomorphic to
`i_{P̄}(D_M σ)`, naturally in finite-length `σ`.

The chart form is the Prop `RationalAubertOppositeInductionStatement` of
`Langlands.Representation.Aubert.General.RationalAubertOppositeInduction`. It concerns
the rational points of a connected reductive group with a maximal split torus and a
generic cocharacter, the standard parabolic `P_K` of a set `K` of simple roots, and
the opposite parabolic of a standard cocharacter `ζ` of `K`. That module derives the
statement from natural involutivity of the Aubert functor and its compatibility with
Jacquet functors
(`rationalAubertOppositeInductionStatement_of_involutivity_of_jacquet`). This file
takes the chart statement as a hypothesis `h` throughout and does not prove it.

Everything is in the namespace
`Langlands.Endoscopy.CoTempered.RationalRealization.OppositeParabolicData`. Here `D` is
a `RationalRealization F G`: a rational chart `D.chart` over the nonarchimedean local
field `F`, with an isomorphism of topological groups `D.equiv : D.chart.X ≃ₜ* G` onto
the concrete group `G`. Representations are complex smooth representations
`SmoothRep.{0,u,max (u+1) v} ℂ`.

## The parabolic data

`OppositeParabolicData D` consists of:

- a finite set `K` of simple roots of the chart and a cocharacter `ζ` with
  `standard : IsStandardCocharacter … (rootSet … K) ζ`. That is, `ζ` vanishes on the
  roots of `K` and is positive on the other simple roots;
- subgroups `P`, `M`, `U`, `oppositeP`, `oppositeU` of `G` with semidirect
  decompositions `decomp : P = M ⋉ U` and `oppositeDecomp : oppositeP = M ⋉ oppositeU`,
  where `U` and `oppositeU` are closed;
- the matching with the chart: `pointP`, `pointM`, `pointU` say that `y` lies in the
  standard parabolic, standard Levi or standard unipotent subgroup of `K` if and only
  if `D.equiv y` lies in `P`, `M` or `U`. `pointOppositeP` and `pointOppositeU` say the
  same for the opposite parabolic and opposite unipotent subgroup of `ζ` and
  `oppositeP`, `oppositeU`.

From these, `leviEquiv : levi … K ≃ₜ* R.M` is the restriction of `D.equiv` to the
Levi subgroups (`GroupTransport.subgroupEquiv`). The theorems `mem_P_iff`, `mem_M_iff`,
`mem_U_iff`, `mem_oppositeP_iff` and `mem_oppositeU_iff` restate the matching through
`D.equiv.symm`. `LeviRoots` is the type of simple roots of the standard Levi scheme
`M_K` with respect to the same torus and cocharacter.

## The functors

- `leviAubertFunctor` (given `[LinearOrder R.LeviRoots]`) is the Aubert functor of `M`:
  pull back along `leviEquiv` to `M_K`, apply `rationalLeviAubertFunctor` (the Aubert
  functor of the Levi scheme `M_K`), and pull back along `leviEquiv.symm`.
  `leviAubertFunctor_preservesFiniteLength` says that it preserves finite length.
- `inductionFunctor` and `oppositeInductionFunctor` are the normalized parabolic
  inductions `normalizedInductionFunctor` from `P` and from `oppositeP`.
- `inductionChartIso` and `oppositeInductionChartIso` match them with the canonical
  standard and opposite inductions of the chart:
  `canonicalStandardInductionFunctor … K ⋙ pullbackFunctor D.equiv.symm ≅
  pullbackFunctor leviEquiv.symm ⋙ inductionFunctor`, and likewise for `ζ`. Both are
  instances of `GroupTransport.inductionIso`.
- `induction_preservesFiniteLength` and `oppositeInduction_preservesFiniteLength`
  transport finite-length preservation from the chart inductions
  (`GroupTransport.inductionPreservesFiniteLength_transport`).

The Aubert functor of `G` is `D.aubertFunctor` of
`Langlands.Endoscopy.CoTempered.RationalAubertAction`.

## Theorem B.2.3(5) on `G`

For `h : RationalAubertOppositeInductionStatement`:

- `chartOppositeInductionIso h` is the instance of `h` at the chart, `K` and `ζ`.
- `transportedOppositeInductionIso h` applies `transportInductionIso` (in
  `AubertInductionTransfer`) with the pullback equivalences along `D.equiv` and
  `leviEquiv`. The result relates the conjugated functors on the representations of `M`
  whose pullback to `M_K` has finite length.
- `toTransported` sends a finite-length representation of `M` to that subcategory, by
  finite-length preservation of the pullback along `leviEquiv`.
  `toTransported_comp_ι`, `aubertFunctor_eq_transport` and
  `leviAubertFunctor_eq_transport` are the definitional equalities, proved by `rfl`,
  that identify the conjugated functors and inclusions with `D.aubertFunctor`,
  `leviAubertFunctor` and the inclusion of finite-length representations.
- `oppositeInductionIso h` is the main result:

  ```
  (finiteLengthProperty R.M).ι ⋙ R.inductionFunctor ⋙ D.aubertFunctor ≅
    (finiteLengthProperty R.M).ι ⋙ R.leviAubertFunctor ⋙ R.oppositeInductionFunctor
  ```

  It is `transportedOppositeInductionIso h` whiskered by `toTransported`, between the
  isomorphisms `eqToIso` of these equalities. So for finite-length `σ`, `D_G(i_P σ)` is
  isomorphic to `i_{P̄}(D_M σ)`, naturally in `σ`.
- `inductionAction`, `oppositeInductionAction` and `leviAubertAction` are the
  inductions and the Aubert functor of `M` between full finite-length categories
  (`SmoothRep.finiteLengthAction`). `oppositeInductionActionIso h :
  R.inductionAction ⋙ D.aubertAction ≅ R.leviAubertAction ⋙ R.oppositeInductionAction`
  is `liftInductionIso` applied to `oppositeInductionIso h`. These are the categories
  and functors of `AubertModel`.
- `dualMap_oppositeInductionActionIso h f` is the compatibility with maps of inducing
  representations: through the components of `oppositeInductionActionIso h`, the
  Aubert dual of the map induced from `P` by `f` is the map induced from `P̄` by the
  Aubert dual of `f`. This is the form of the field `dualE` of `AubertPiece` (in
  `AubertComparisonStatement`). It is `dualMap_inductionIso`.

## Provenance

The statement follows AGIKMS Theorem B.2.3(5) (p. 159). The source attributes it to
Bernstein's notes on representations of p-adic groups, Theorem 31(4). The source
states it for a connected reductive group and any parabolic subgroup. Here the
parabolic is matched with the standard parabolic `P_K` of a chart, and the opposite
parabolic is the one given by a standard cocharacter `ζ`. These are the parabolic
subgroups occurring in AGIKMS Appendix B.3. The passage from the chart statement to
the concrete group is derived bookkeeping: transport along the chart isomorphism and
its restriction to the Levi subgroups.
