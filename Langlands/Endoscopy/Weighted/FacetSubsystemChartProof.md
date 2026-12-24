# A chart on a same-torus reductive subgroup: proof of `SubsystemChartStatement`

This module proves `Facet.SubsystemChartStatement` (module `FacetSubsystem`) as the theorem
`Facet.subsystemChart`. Take a tame chart `C : Chart R P` and a homomorphism `j : H ⟶ C.G` of
group schemes over `F`, where `H` is affine over `F`, that passes the test
`Chart.Subsystem S j`: `j` is a closed subgroup, `H` is connected reductive, every geometric
point of the chart torus factors through `j`, and the differential of `j` meets the root lines of
`C` exactly in the roots of `S`. Then there is a chart `E : Chart S P` with `E.G = H` such that
`C.Restricts E h.subset j`. The hypothesis `C.Realizes t` of the statement is not used.

The proof constructs a `Chart.Placement C j` (module `FacetSubsystemPlacement`) and then applies
`Placement.chart` and `Placement.restricts` from that module. A placement consists of a Galois
pinning datum `p` on `H`, a geometric point `g` of `H` and an isomorphism `e` from the chart torus
onto the torus of `p`, such that the torus of `p`, conjugated by `g` and mapped by the base change
of `j`, is the chart torus `C.torusIncl`. Write `K` for the separable closure of `F`.

The mathematics is standard (Borel, *Linear algebraic groups*, 2nd ed., GTM 126). A closed
subgroup that contains the `K`-points of a torus contains the torus, because the `K`-points of a
smooth `K`-variety are dense (Borel, AG.13.3). A maximal torus of `G` that lies in `H` is maximal in
`H`. A connected reductive group over `F` has a maximal torus defined over `F` (Borel, 18.2), which
splits over `K` (Borel, 8.11). Two maximal tori of `H` over the separably closed field `K` are
conjugate by a `K`-point (Borel, 20.9).

## Factoring through a closed subgroup

`GroupScheme.exists_factor_of_rationalPoints_of_isSepClosed`: let `K` be separably closed, let
`i : T ⟶ G` be a homomorphism of group schemes over `K` with `T` smooth, and let `j : M ⟶ G` be a
closed subgroup. If every `K`-point of `T` maps under `i` to a `K`-point that factors through `j`,
then `i = a ≫ j` for a homomorphism `a : T ⟶ M`.

The proof has three steps.

1. The preimage under `i` of the closed image of `j` is closed and contains every `K`-point of `T`.
   The `K`-points are dense (`hasDenseRationalPoints_of_smooth_of_isSepClosed`), so the preimage
   is all of `T`.
2. `T` is reduced (`SmoothReducedBase.isReduced_of_smooth_over_spec`). So the morphism of schemes
   underlying `i` lifts through the closed immersion of `j`
   (`ReducedClosedSubspace.exists_lift_isClosedImmersion_over`).
3. The lift shows that the subgroup functor `SubgroupFunctor.range i` is contained in
   `SubgroupFunctor.range j`. The closed subgroup `j` represents its range, so
   `SubgroupFunctor.IsRepresentedBy.factorHom` gives the homomorphism `a`, and
   `IsRepresentedBy.factorHom_comp` gives `a ≫ j = i`.

## The chart torus lies in the subgroup

`Chart.Subsystem.exists_torusLift`: the chart torus over `K` factors as `f ≫ (BC).map j` with
`f : C.p.toSplitPinning.torus.toGrp ⟶ (BC).obj H`, where `BC` is base change from `F` to `K`.
The chart torus is split, hence smooth. The base change of `j` is again a closed subgroup
(`IsClosedSubgroup.baseChange`). By the factorization above it suffices to lift `K`-points. A
`K`-point of the base change is a geometric point of the group over `F`
(`AffineWeil.sectionsCoeffEquiv` and `Lie.affineBaseChangeEquiv`). For such points the clause
`h.torus` of `Chart.Subsystem` gives the lift. The private lemma `sectionsCoeffEquiv_comp'`
says that `sectionsCoeffEquiv` commutes with composition by a homomorphism.

## A Galois pinning on the subgroup

`Facet.exists_galoisPinningData`: every connected reductive group `H` over `F` that is affine over
`F` carries a `GaloisPinningData F K H`. The proof takes the following steps.

1. `maximalTorusExistence` gives a maximal torus `T` of `H` over `F`.
2. `maximalTorusBaseChange` makes its base change maximal in `(BC).obj H`, and
   `AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure` makes that base change
   split.
3. `rootDatumExistence` gives a reduced root datum of the split maximal torus.
4. `RootDatumBase.base` gives a base, and `RootPinning.ofSplitMaximalTorus` gives the simple root
   vectors.

## The placement

`Chart.Subsystem.exists_placement`: a subgroup passing `Chart.Subsystem S j` admits a placement
of the chart torus. The proof takes the following steps.

1. Let `f` be the lift of the chart torus from `exists_torusLift`, and let `p` be a Galois pinning
   datum on `H` from `exists_galoisPinningData`.
2. `f ≫ (BC).map j` is the chart torus, which is maximal in `(BC).obj C.G`
   (`IsMaximalTorus.comp_iso`). So `f` is a maximal torus of `(BC).obj H`
   (`IsMaximalTorus.of_comp`), and it is a maximal split torus because it is split
   (`IsMaximalTorus.isMaximalSplitTorus`). The same holds for the torus of `p`.
3. `smoothMaximalSplitTorusConjugacy` over `K` gives a `K`-point `z` of `(BC).obj H` and an
   isomorphism `e` of tori. Conjugation by `z` carries the inclusion of the torus of `p` to
   `e.hom ≫ f`.
4. The placement takes for `g` the geometric point of `H` that corresponds to `z`, so that
   `sectionOver K g = z`, and for its torus isomorphism `CommGroupScheme.isoOfGroupIso e.symm`.
   Its square follows from step 3 and `f ≫ (BC).map j = C.torusIncl`.

The conjugating point `g` is geometric, and the torus of the pinning is any maximal torus of `H`
over `F`. Neither is required to be rational or to come from the chart torus.

## The theorem

`Facet.subsystemChart`: given `h : C.Subsystem S j`, choose a placement `b` and take
`E = b.chart h`, whose group is `H`, with `e = Iso.refl H`. Then `C.Restricts E h.subset j` is
`b.restricts h`.

The theorem is stated with the universe parameters of the statement,
`SubsystemChartStatement.{i,x,y,r,u}`.
