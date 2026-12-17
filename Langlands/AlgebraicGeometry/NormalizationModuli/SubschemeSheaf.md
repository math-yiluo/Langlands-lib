# The sheaf of flat closed subschemes

For an arbitrary scheme $X$ over $S$, `subschemeFunctor X` sends a scheme
$T\to S$ to the set of ideal sheaves on $X_T$ whose closed subschemes are
flat and locally of finite presentation over $T$. Restriction is extension
of the ideal along `FiniteFlatSubschemeParameter.testMap`. The pullback
square for the closed subscheme shows that restriction preserves the two
properties.

`subschemeFunctor_isSheaf` derives the Zariski sheaf property from gluing
of ideal sheaves and locality on the target of flatness and local finite
presentation. Given an open cover of $T$, `testCover` expresses its pullback
to $X_T$ as a cover by changes of test. For two maps from $V$ to members
of this new cover with equal composites to $X_T$, the projections to $X$
agree. Their projections to the corresponding members of the original
cover agree over $T$. By compatibility of the given sections, the ideals
agree after restriction to $X_V$. Restrict once more along the graph of
the common map $V\to X$ to obtain the equality of ideals on $V$.

Thus `Scheme.IdealSheafData.exists_comap_eq_of_openCover` applies to the
pulled-back cover. The resulting ideal is unique by
`HilbertSchemeUniversalFamily.eq_of_comap_eq`. On each member of the
original cover the resulting closed family is isomorphic to the prescribed
one. This gives both local properties by `flat_fp_of_testCover`. Finally
`Picard.isSheaf_zariski_over_of_openCover` converts gluing on open covers
into the sheaf property on the big Zariski site over $S$.
