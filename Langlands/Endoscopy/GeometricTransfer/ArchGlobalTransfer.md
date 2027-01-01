# Global geometric transfer for an archimedean matching problem

Mœglin–Waldspurger, vol. 1, I.5.6–7, pp. 131–135, describe the geometric
spaces and transfer by duality with dual Haar lines. Here we construct a
single summand of the transpose before fixing any support, using one source
chart and one auxiliary extension. The hypotheses are those of
`SmoothProblem.Data`, including existence of matching tests, density of the
matching rows and continuity of the stable orbital integrals on the regular
locus.

`projectedGeom_eq_fibers` treats a parameter constant on passage to the
semisimple part and separating geometric semisimple classes. A finite union
of stable classes has finite parameter image since stable conjugacy implies
geometric conjugacy. Conversely, each realized parameter fiber lies over
the geometric class of the semisimple part of any point in it. Thus
`geometricRepresentatives` and `JordanParameter.finiteOrbits` give a finite
rational orbit cover. An unrealized fiber has the empty cover. This proves
equality of the two submodules for any projection of the test points.

`SmoothProblem.Data.comp_mem_all` uses `GeometricNorm.exists_parameters`.
The closed geometric orbit of the semisimple part of the source chart origin
supplies a `ClassFiber`, whose target comparison holds for **all** semisimple
target points. The parameter description of support now lets
`Parameters.comp_geometric` carry the geometric dual of the stable quotient
into the geometric dual of the source quotient.

`transposeAll` precomposes with test transfer and `transferAll` tensors the
result with the dual measure lines in Haar coordinates. `transferAll_pairing`
contracts the lines and `transferAll_matches` evaluates on a matching test
pair, including the factor `twistDet` in the target normalization.
`transferAll_restrict` identifies the restriction to each finite family of
closed geometric orbits with `transferGeom` after the two inclusions.
It follows by passing to Haar coordinates, where both sides are the same
composition. The support in this restriction is geometric. For real groups
further distinctions between stable classes within one geometric class may
be necessary.
