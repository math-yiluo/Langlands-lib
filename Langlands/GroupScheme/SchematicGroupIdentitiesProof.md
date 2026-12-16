# Schematic density and the group laws

`Langlands.GroupScheme.schematicGroupIdentities` proves
`SchematicGroupIdentitiesStatement`. It adapts the generic fibre argument
for integral models in `Langlands.GroupScheme.IntegralModel.GenericCommutativity`
to a quasi-compact schematically dominant map of bases $b:T\to S$.

For an $S$-scheme $X$ flat over $S$, the morphism $X_T\to X$ is
schematically dominant, by flat base change of $b$. If two maps from
$X$ to a separated $S$-scheme $Y$ agree over $T$, composing that equality
with the projection to $Y$ shows that they agree after precomposition
with $X_T\to X$. `SchematicHomEquality.over_hom_ext` then makes them
equal. This proves `SchematicHomEquality.pullback_injective`.

For a flat separated group scheme $H$, apply this injectivity to
the two orders of multiplication on $H\times_S H$. The comparison
isomorphism for products under pullback intertwines the two switches of
factors. The resulting equality over $T$ is precisely commutativity of
$H_T$.

For a morphism from a flat group scheme $H$ to a separated group scheme
$G$, `Langlands.AbelianScheme.isMonHom_of_map` reduces preservation of
the unit and multiplication to the same injectivity on maps to $G$ with
sources $S$ and $H\times_S H$. Both are flat over $S$. No flatness of
$G$ is needed. Thus in the setting of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §2.1, pp. 29–30, once an extension
$\chi^*J\to I$ exists as a scheme morphism, the group laws can be
tested on a quasi-compact schematically dense regular open when
$\chi^*J$ is flat and $I$ is separated over the base.
