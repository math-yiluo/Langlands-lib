# Monodromy and inertia on the pointed normalization strata

`PointedMonodromyStatement` formulates the component description and
its variation in Ngô, *Le lemme fondamental pour les algèbres de Lie*
(2010), §§5.4.2–6, printed pp. 95–97. Take the universal normalization
of the cameral family over the generically regular open and pull its
base back along the map forgetting a lift at a fixed rational point.
For **every** radicial stratification of this last projection, as in
§5.3.3, there is a unique labelling satisfying `IsPointedMonodromy`.
The characteristic can come from any finite type family over an
algebraically closed field. Taking `evaluation X e` gives the Hitchin
family.

At every geometric point of the pointed scheme, the label must be the
pair of `IsSplitCameralPair` for the restricted characteristic. The toral
coordinate is the universal lift evaluated there. The coordinate on the
splitting cover is the fixed rational lift extended to that geometric
field. In particular the choice of a component on the normalization is
part of the geometric specification. The first subgroup is inertia,
normal in the second subgroup, the component stabilizer. Inertia is also
contained in the Weyl factor, the kernel of projection to the deck
group. The statement allows a finite étale splitting torsor with the
indicated geometric frame law. For the connected cover in §5.4.2 the
deck group is the geometric outer image.

Both subgroups can only decrease under specialization. The simultaneous
lower loci are closed and the exact loci are locally closed in the
pointed scheme. These assertions concern the underlying sets, which
specify the corresponding reduced locally closed subschemes. They do
not assert descent of the individual strata to a smaller ground field.

The family comparison uses `MarkedSplitCameral` for the marked split
cover, `PointedSplitNormalization` for its simultaneous normalization,
`StratifiedMonodromy` for the frontier order and `SplitCameralPair` for
comparison with the individual curves. The order hypothesis on the Weyl
group suffices since an element fixing a point has trivial deck component.
