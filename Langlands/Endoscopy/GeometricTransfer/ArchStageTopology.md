# Derivative coordinates on a fixed support stage

Let $V$ be an `ArchTest.Space` on $G$ and $K$ a compact set downstairs.
`Space.coordinates` sends a test in `V.stage K` to its derivatives under
all finite words of left regular Lie derivatives, each viewed as an element
of $C(G,\mathbb C)$. The empty word recovers the test.

`stageTopology_eq` identifies the fixed support topology with the induced
topology from this product. Indeed compact-open convergence of each word
is equivalent to convergence of its restrictions to every compact set.
`stageTopology_basis` permits restriction to words in a real Lie algebra
basis. `globalWord_expand` uses the manifold differential to show real
linearity in one direction and expands that direction in the basis.
Inducting on the length of the suffix still to expand gives continuity for
every word. This is the basis argument of `SmoothDerivativeBasisTopology`
applied to smooth functions with values of the derivatives in the
compact-open function space.

For a finite-dimensional model and a weakly locally compact σ-compact
group, the basis words form a countable set and the compact-open spaces
are metrizable. Thus `stage_firstCountable` follows. Independently,
`stageUniform` uses the original product of compact restrictions to
give the additive uniformity, and the linear coordinate maps give local
convexity and continuity of real scalar multiplication. Injectivity gives
the Hausdorff property.

These results concern the topology of `ArchTest` based on
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.2, pp. 120–121. Completeness would require an additional argument
about limits of smooth tests.
