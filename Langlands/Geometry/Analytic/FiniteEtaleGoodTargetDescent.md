# Descent along finite étale affinoid covers into targets with chart neighbourhoods

Notation as in the module `FiniteEtaleChartGluing`: `K` is a complete
ultrametric normed field, possibly trivially normed. `f : A → B` is a finite
Banach map of presented affinoid algebras with `v`-small spectra, and
`M(f) = localizationFunctor.map (SmallAffinoidSpectrum.map f)` is the
localized map between the small saturated spectra `M(B)` and `M(A)`. The map
`g : M(B) ⟶ T` *equalizes `M(f)`* if `a ≫ g = b ≫ g` whenever
`a ≫ M(f) = b ≫ M(f)`.

The hypothesis on the target `T`, a saturated atlas presentation, is that every
point `t` has a chart whose range is a neighbourhood of `t`. This is the chart
form of Berkovich's condition that `T` is *good*, that is, that every point has
an affinoid neighbourhood.

This module proves
`FiniteEtaleAffinoidHomDescentGoodTargetStatement.{u, v}` in three steps.

1. *Local charts on the base.* A chart neighbourhood in `T` of the image of one
   point of a fibre gives an open neighbourhood `W` of the base point over which
   `g` lands in that chart (`exists_isOpen_of_chart_mem_nhds`). Charts of `M(A)`
   inside `W` are then *good base charts* (`GoodBaseChart`), and these charts
   locally refine `M(A)` (`locallyRefines_goodBaseChart_of_chart_mem_nhds`).
2. *Bounded affinoid descent on each chart.* Over a good base chart `c`, `g`
   lands in one chart `e` of `T`, an affinoid target. The base change of `f` to
   `c` is again finite Banach, flat and surjective on spectra, so bounded descent
   of affinoid algebra maps gives a local map from the spectrum of `c` to `T`
   (`exists_chart_descent` in `FiniteEtaleChartGluing`).
3. *Gluing.* The local maps agree on overlaps because `M(f)` is étale and
   surjective on points, and they glue to `h : M(A) ⟶ T` with `M(f) ≫ h = g`
   (`exists_hom_of_finiteEtale_of_locallyRefines` in `FiniteEtaleChartGluing`).

## `exists_isOpen_of_chart_mem_nhds`

Let `f` also be surjective on Banach spectra, let every point of `T` have
a chart neighbourhood, and let `g` equalize `M(f)`. Then every point `x` of
`M(A)` has an open neighbourhood `W` and a chart `e` of `T` such that `g` maps
every point of `M(B)` lying over `W` into the range of `e`.

Proof. The spaces of `M(B)` and `M(A)` are homeomorphic to the Banach spectra
of `B` and `A` (`SmallAffinoidSpectrum.spectrumHomeomorph`). Hence the space
of `M(B)` is compact and that of `M(A)` is Hausdorff. Surjectivity on spectra
gives a point `y₀` of `M(B)` over `x` (`SmallAffinoidSpectrum.map_spectrumHomeomorph`).
Choose a chart `e` whose range is a neighbourhood of `g y₀`, and let `O` be the
interior of that range. The complement `C` of `g⁻¹(O)` is closed in the compact
space of `M(B)`, hence compact. Its image under the base map of `M(f)` is
compact in a Hausdorff space, hence closed. Let `W` be the complement of that
image, an open set.

If a point `y` of `C` lay over `x`, then `g y = g y₀` by `map_eq_of_baseMap_eq`,
because `g` equalizes `M(f)`. This is impossible, since `g y₀ ∈ O` and `g y ∉ O`.
So `x ∈ W`. A point lying over `W` is not in `C`, so `g` maps it into `O`, and
hence into the range of `e`.

## `locallyRefines_goodBaseChart_of_chart_mem_nhds`

Under the same hypotheses, the ranges of the charts `c` of `M(A)` with
`GoodBaseChart f T g c` locally refine `{univ}`. In other words, at every point
`x` finitely many good charts contain `x` and their ranges cover a
neighbourhood of `x`.

Proof. Take `W` and `e` from the previous result. The saturated presentation
of `M(A)` has all local domains, so the open set `W` is an analytic domain
(`IndexedAffinoidAtlas.HasAllLocalDomains.isOriginalChartDomain_of_isOpen`). By
`AtlasTopology.isQuasinet_restrictedFamily_iff`, finitely many charts contained
in `W` contain `x`, and their ranges cover a neighbourhood of `x` in `W`. Since
`W` is open, this is a neighbourhood of `x` in `M(A)`. Every point of `M(B)`
lying over one of these charts lies over `W`, so `g` maps it into the range
of `e`. Each of these charts is therefore good, with the chart `e`.

## `exists_hom_of_finiteEtale_of_chart_mem_nhds`

**Theorem.** Let `f : A → B` be finite Banach, algebraically finite étale and
surjective on Banach spectra. Let `T` be a saturated atlas presentation every
point of which has a chart whose range is a neighbourhood of it. Then every
`g : M(B) ⟶ localizationFunctor.obj T` that equalizes `M(f)` factors as
`M(f) ≫ h`.

Proof. The previous result supplies the covering hypothesis of
`exists_hom_of_finiteEtale_of_locallyRefines` (module `FiniteEtaleChartGluing`),
which then gives `h`. That theorem carries out steps 2 and 3 as follows.

- Finite étale gives flatness of `f` (`BoundedAlgHom.algebraicallyFiniteEtale_iff`).
  The localized map `M(f)` is étale (`SmallAffinoidSpectrum.map_etale_of_finite_pointwiseEtale`)
  and surjective on points.
- For each good base chart `c` with its chart `e` of `T`, `exists_chart_descent`
  writes the localized inclusion of `c` as `M(ρ)` for a bounded map `ρ` from `A` to
  the chart algebra of `c`. It then applies `exists_baseChange_descent`. There the
  right map `r` of the completed pushout `P` of `f` and `ρ` is finite Banach, flat
  and surjective on spectra. The composite `M(P) ⟶ M(B) ⟶ T` has its points in
  the range of `e`, so it factors through the chart inclusion of `e`, and the factor
  agrees on the two projections of the self-pushout of `r`. It descends along
  `M(r)` by `SmallAffinoidSpectrum.exists_unique_localizedHomDescent` (module
  `FiniteProjectiveBoundedDescent`). That result is bounded descent of affinoid
  algebra maps along a finite faithfully flat map, based on a bounded retraction.
  The outcome is a local map `l c` with `w ≫ l c = p ≫ g` whenever
  `w ≫ ι_c = p ≫ M(f)`.
- `descent_compat_of_etale` makes the family `l c` compatible on overlaps of
  charts. `exists_hom_of_chartCover` glues it to `h` with `ι_c ≫ h = l c`.
- To verify `M(f) ≫ h = g`, the charts of `M(B)` mapped by `M(f)` into a good
  chart cover `M(B)` (`locallyRefines_charts_into`). On each of them the two
  sides agree by `exists_smallChartLift` and the defining property of `l c`.
  `localizedHom_ext_of_chartCover` concludes.

## `finiteEtaleAffinoidHomDescentGoodTarget`

This theorem proves `FiniteEtaleAffinoidHomDescentGoodTargetStatement.{u, v}`
by applying `exists_hom_of_finiteEtale_of_chart_mem_nhds` to the arguments of
the statement. The universes `u` of the field and `v` of the small spectra and
chart indices stay independent, and the field may be trivially normed.

## Comparison with the source

The existence part of the proof of Berkovich's Proposition 4.1.3 fixes a
point `y` of the base and a point `z` over it. It takes an affinoid
neighbourhood `U` of `g(z)` in the good target. It then uses openness of the
finite flat map to find an affinoid neighbourhood `V` of `y` with
`φ⁻¹(V) ⊆ g⁻¹(U)`, using the kernel-pair condition to compare points of a fibre.
Finally it reduces to the affinoid case over `V` with the affinoid target `U`.

The proof here follows this route with three changes.

- Charts replace affinoid domains.
- The base neighbourhood is the complement of the image of the closed set
  `M(B) \ g⁻¹(O)`. It is open because a map from a compact space to a
  Hausdorff space is closed, so openness of `M(f)` is not used.
- Compatibility of the local maps comes from étale descent of morphisms
  (`descent_compat_of_etale`) and not from the uniqueness part of the
  proposition.

The affinoid case is the bounded descent of `FiniteProjectiveBoundedDescent`.

Source. Vladimir G. Berkovich, *Étale cohomology for non-Archimedean analytic
spaces*, Publ. Math. IHÉS 78 (1993), Lemma 4.1.1 (printed p. 82) and
Proposition 4.1.3 with its proof (printed pp. 83–84);
[Numdam](https://www.numdam.org/item/PMIHES_1993__78__5_0/).
Literature ID `berkovich-1993-etale-cohomology`, SHA-256
`06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`.
