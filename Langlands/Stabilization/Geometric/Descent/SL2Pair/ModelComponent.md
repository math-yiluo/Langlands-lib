# Components of the quarter-turn centralizer

This construction supplies the component data of Arthur, *A stable trace
formula I*, §4, pp. 51–53, for the centralizer entering *A stable trace
formula II*, §2, (2.8). It uses `CentralizerStatement` for connected
reductivity of the model over $\mathbb Q$.

Write $T$ for the norm-one torus of $\mathbb Q(i)/\mathbb Q$.
`modelDerived` includes the second factor of $T\times SL_2$. It is closed
because it is a section of the second projection with separated target
for the inclusion. On every test scheme, commutativity of the torus
makes the first coordinate of each commutator trivial. The second factor
is semisimple and hence perfect. These facts identify the inclusion with
the scheme-theoretic derived subgroup (`modelDerived_isDerived`).
`modelComponent` uses the identity cover of the simply connected $SL_2$.

Over a characteristic-zero extension $K$ of $\mathbb Q$, `modelAt` uses
the scalar extension of the entire model and the standard $SL_2$ over
$K$ for the derived group and its cover. Formation of the derived group
commutes with base change from the field. Precomposition by the inverse
of `SpecialLinear.baseChangeModelIso` therefore gives the required local
inclusion. `modelLocalization` uses that isomorphism on the cover and
the identity on the extended model.

Assuming `Hilbert90Statement`, a cocycle in the cover is a coboundary.
Projecting a solution to the component proves the triviality of the
image of the cohomology map, both over $\mathbb Q$ and over $K$. This is
the condition in `SingleComponent.isK_iff`.
