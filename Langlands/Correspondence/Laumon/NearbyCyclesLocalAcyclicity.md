# Local acyclicity and the vanishing of nearby cycles on the strict charts

`Langlands.Henniart.Laumon.LocallyAcyclicNearbyVanishingStatement` concerns a chart
`f : X ⟶ Spec A` and a ring map `ι : A →+* endStrictRing k` for a finite field `k`. Write
`S^nr = endStrictTrait k` and `X^nr = strictChart ι f = X ×_{Spec A} S^nr`. The maps
`strictChartProjection ι f` and `strictChartStructure ι f` are the projections to `X` and `S^nr`,
respectively. The special fibre `X^nr_s̄` is `strictChartSpecial ι f`. For a point `x` of that
fibre, `strictChartPoint ι f x` is its image in `X^nr`.

Let `T` be a finite discrete commutative ring in which the characteristic of `k` is a unit,
and let `T̲ = Profinite.continuousMapRingObj T`. The input `G` is a small étale sheaf of
`ULift T`-modules on `X`. The input `B` is a derived object of `T̲`-modules on `X_proét` whose
image under weil-conjectures' `finiteCoefficientDerivedEquivalence X T` is isomorphic to
`ν^* G` in degree zero, where `comparisonUpperStar` is the inverse image `ν^*` from the étale
to the pro-étale site.

For an open `V` of `X^nr_s̄`, assume both conditions at every geometric point `x` of `V` with
values in an algebraically closed field in universe `u`.

- The stalk of `G` at the composite point in `X` is zero.
- The structure map `X^nr ⟶ S^nr` is locally acyclic at the composite point in `X^nr`
  relative to the underlying abelian sheaf of the pullback of `G`, in the sense of
  `AlgebraicGeometry.Etale.IsLocallyAcyclicAtRelative`.

Then the derived inverse image along `V.ι` of `chartNearbyCycles T̲ ι f B` is a zero object.
The nearby cycles here are those of the pullback of `B` to `X^nr`, computed with
`traitNearbyModel ι f` using the separably closed geometric generic field
`Ω_s = endGenericClosure k`. The statement is in universe `u` and quantifies over arbitrary
charts of the displayed form and degree-zero étale inputs.

## Mathematical argument

The stalk formula identifies the nearby stalk at `x` with cohomology on the fibre
`X^nr_(x) ×_{S^nr} Spec Ω_s`, where `X^nr_(x)` is the strict localization at the composite
point in `X^nr`. This is the computation in SGA 7 XIII, (2.1.3) and Proposition (2.1.4).
`Langlands.Henniart.Laumon.strictNearbyStalkFormula` gives the corresponding isomorphisms
for bounded below finite coefficients of étale origin.

Since `S^nr` is strictly henselian and the image of `x` lies over its closed point, its
strict localization at that image is isomorphic to `S^nr` over `S^nr`. Take the test point
in the definition of local acyclicity given by the algebraic closure of `Ω_s`. Its variety
of vanishing cycles is the base change of the strict-local geometric generic fibre along
a purely inseparable extension. The projection is a universal homeomorphism, so étale
cohomology is invariant under that pullback. Pullback also identifies the stalk of the
coefficient sheaf on `X^nr` with the stalk of `G` at the image point in `X`. Local acyclicity
identifies the degree-zero cohomology with that zero stalk and gives zero cohomology in
positive degrees. The input is a sheaf in degree zero, so negative degrees vanish as well.

The nearby complex is bounded below and of étale origin. This follows from preservation by
inverse image and from the bounded below étale/pro-étale comparison for direct image,
applied to the affine geometric generic projection. The comparison and the finite-coefficient
equivalence reduce detection of the zero restriction to geometric stalks of its étale
cohomology sheaves on `V`.

## Sources

- P. Deligne, *Le formalisme des cycles évanescents*, SGA 7 II, Exposé XIII, Lecture Notes
  in Mathematics 340 (1973), (2.1.3) and Proposition (2.1.4), printed p. 100, PDF p. 19.
  Literature ID `deligne-1973-sga7-xiii-cycles-evanescents`, SHA-256
  `898f984a6010f8088537f6cb3d4fe9d8b20d5a4ffb43e258f613dc35e97f7b2a`.
- The Stacks Project, *Étale Cohomology*, Definition 59.93.1 (Tag 0GJP) and Proposition
  59.45.4 in Section 59.45 (Tag 04DY). Literature ID
  `stacks-etale-cohomology-local-acyclicity-finite-topological-invariance-2026-12-01`,
  SHA-256 `5bf26143d22e64a850ed4a894274cd5a90d2e08fdf53832a06024300a08609b6`.
  [Local acyclicity](https://stacks.math.columbia.edu/tag/0GJP),
  [topological invariance](https://stacks.math.columbia.edu/tag/04DY).
