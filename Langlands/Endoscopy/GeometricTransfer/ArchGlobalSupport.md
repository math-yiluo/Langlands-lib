# Geometric distributions on an archimedean auxiliary extension

Mœglin–Waldspurger, vol. 1, I.5.5–6, pp. 130–133, consider continuous
functionals on invariant and stable test quotients for an auxiliary extension
with a central character. The semisimple support is prescribed in the group
downstairs. We work in one rational chart with its chosen auxiliary data.

`ArchIntegrals.projectedGeom` requires support in the inverse image of a finite
union of rational twisted orbits. The choice of test quotient gives
`auxiliaryGeom` for the invariant quotient and `stableGeom` for the stable one.
By `mem_projectedGeom_iff`, for a connected reductive group and a twist of
finite geometric outer order this is equivalent to support over a finite union
of stable semisimple classes in the chart, with stability as in I.4.4 (st1).
Indeed, the Jordan semisimple parts of the finitely many orbit representatives
suffice by equivariance under rational conjugation. Conversely,
`finiteOrbits_stableUnion` combines the finite orbit covers of
`stableChartRepresentatives`, including the unipotent parts. Monotonicity of
support gives the two implications without a surjectivity condition on the
projection.

`stablePart` consists of the members of `auxiliaryGeom` vanishing on tests
whose stable orbital integrals all vanish. `stableGeomEquiv` identifies
`stableGeom` with this subspace. Pullback preserves the same orbit cover and
is injective because stabilization is surjective. For surjectivity onto the
subspace, take a finite orbit cover of the given distribution and use
`supported_stable_iff` on its inverse image. This argument also works for an
empty cover.
