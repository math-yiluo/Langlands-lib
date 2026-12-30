# Compatible refinements of discrete levels

The spectral comparison can retain the spherical subgroups and torus data
of an initial discrete level while enlarging the finite set of places.
The results here follow from the topology of the adelic group and the
definitions of `Spectral.Enlarges` and `DiscreteCoverage.Refines`.

## Comparing outside subgroups

For two fixed levels $L,N$ of the same central datum, `eventually_enlarges`
shows that every enlargement $M$ of $L$ with sufficiently large $M.V$
also enlarges $N$. Each outside subgroup is the restriction of an open
neighbourhood of the identity in the adelic group. By compactness of
$N.K$, `eventually_awayPart_mem` places its projections into the
neighbourhood for $L$. Projecting again to $M$ gives the required
projection from $N.K$ to $M.K$. Conversely an element of $M.K$ embeds
into $L.K$ and is trivial at $M.V$. By `eventually_away_mem` such
elements lie in the neighbourhood for $N$, giving the embedding into
$N.K$.

`OutsideFits.enlarges` proves the two clauses directly for nested sets of
places with the same prescribed outside factors. `OutsideFits.of_enlarges`
propagates this product description to any enlargement. At a place added
to the larger set, an element supported away from that set has identity
coordinate and hence lies in the prescribed subgroup.

`Matches.closed` uses the equality of the central images and closedness
of the image of the induced torus. Given the fitting and enlargement
statements, compatible archimedean and outside subgroups, all infinite
places in the smaller set and good added finite places,
`realize_transition` identifies tensor extension with `Enlarges.enlarge`
in the larger level space. Injectivity of `adelic` reduces the proof to
equality after outside extension. `Target.realize_transition` transports
this equality along the auxiliary component identification.

## A common level for source tests

`Discrete.refinements Lv L E` consists of refinements of $L$ that contain
$E$ and have the prescribed outside factors on every component. If each
component has one level with those factors, `eventually_compatible` applies
the compactness comparison simultaneously to the finitely many components.
`cofinal` then uses `eventually_discreteLevel` with the zero test.
`directed` takes a compatible refinement of the first level containing the
places of the second. Both have the initial spherical and torus data,
so the result refines both.

For ordinary transfer data, `source_covers_finite` uses `LevelsStatement`
and goodness outside the exceptional set to supply the initial component
levels. Given `FitsStatement`, `CoverageStatement` and the archimedean
compatibilities, it takes the union of the thresholds from
`Discrete.threshold` for a finite family of projected tuples. A single
compatible refinement beyond this union, the transfer exceptional set
and any additional prescribed finite set realizes each tuple by a tensor
space element.
