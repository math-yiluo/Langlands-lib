# Topological invariance of relative local acyclicity

`Langlands.AlgebraicGeometry.locallyAcyclicUniversalHomeomorphism` proves
`LocallyAcyclicUniversalHomeomorphismStatement`. If `ρ : Z ⟶ W` is a universal
homeomorphism, `h : W ⟶ S`, `z` is a geometric point of `Z` and `G` is an abelian
étale sheaf on `W`, then `ρ ≫ h` is locally acyclic at `z` relative to the inverse
image of `G` if and only if `h` is locally acyclic at `z ≫ ρ` relative to `G`.
The condition tests the canonical specialization map in degree zero and
vanishing of cohomology in positive degrees.
[Stacks Project, Definition 59.93.1 (0GJP)](https://stacks.math.columbia.edu/tag/0GJP).

The pointed universal property makes the strict henselization map for
`ρ ≫ h` the composite of those for `ρ` and `h`, after transporting along the
isomorphism induced by associativity at `z`. By
`Scheme.isPullback_strictHenselization_of_isUniversalHomeomorphism`, the map
between the strict henselizations of `Z` and `W` is a base change of `ρ`.
Pullback pasting over a geometric point of the strict henselization of `S`
gives a second cartesian square, from the varieties of vanishing cycles to the
strict henselizations of `Z` and `W`. Both horizontal maps are universal
homeomorphisms. The associativity isomorphism transports the geometric points
of the base strict henselization in both directions.

In degree zero the strict-local germ comparison identifies each
`localAcyclicityAlpha` test with invertibility of pullback on sections along
the corresponding projection from the variety of vanishing cycles.
`globalSectionsUpperStarMap_comp_squareUpperStarIso` relates these two
pullbacks along the cartesian square. Naturality in the coefficient sheaf
accounts for the pullback isomorphism from the strict henselization square.
The maps on sections along the two horizontal universal homeomorphisms are
isomorphisms, so the two degree-zero tests are equivalent.

For positive degrees, pasting the two squares gives the coefficient
isomorphism on the varieties of vanishing cycles via `squareUpperStarIso`.
`Scheme.nonempty_sheafH_extDerivedIso` compares the cohomology of a sheaf placed
in degree zero with `Sheaf.H`. The comparison isomorphisms on the two varieties
and `Etale.cohomologyEquiv` along their universal homeomorphism transport the
zero-object condition in each degree.
[Stacks Project, Proposition 59.45.4 (03SI)](https://stacks.math.columbia.edu/tag/03SI),
[Theorem 59.45.2 (04DZ)](https://stacks.math.columbia.edu/tag/04DZ).
