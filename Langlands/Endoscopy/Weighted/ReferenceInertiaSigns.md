# Detecting the dual permutation on the geometric torus

`WeylCup.WordPair.PairedSigns.dualInertia` obtains the dual inertia data of `ReferenceIntegralFrame` from the pinned torus of an integral model and a common action on the simple roots. This is an internal criterion for evaluating the unramified reference in the comparison of Waldspurger §5.4 with the absolute formula of Moeglin–Waldspurger I.6.3 (13).

## Geometric signs

`IntegralChart.ExtendsTorus.fixed_sign` concerns a maximal torus with a reductive integral model as in `ReferenceIntegralTransport`. Every geometric point of the torus with square one is fixed by inertia. Indeed the torus splits over the inertia fixed field by `DiagramFixedSubtorusProof.split_unramified`. All geometric characters then descend to this field by bijectivity of base change for the character lattice. Compatibility of character extension with restriction of Galois automorphisms shows that inertia fixes these characters.

Over the separable closure a point with square one takes values in $\{1,-1\}$ under every character. The Galois action therefore preserves its character values. The proof uses `EquivariantCharacterValueDescent.inverseConjugate` and separation by characters on a split torus. The closed torus inclusion is injective on points and intertwines the Galois actions, giving the result in the ambient group.

## Compatibility with the dual pinning

`PairedSigns` requires the dual rank one subgroups to generate. For each Weil element and each simple root $i$, it asks for an index $j$ such that the geometric action takes the embedded $\alpha_i^\vee(-1)$ to $\alpha_j^\vee(-1)$ and the complex action transports both root subgroups from index $i$ to $j$ with their parameters unchanged. This records only the indicated evaluations of the common pinned action. It allows a nontrivial permutation for general Weil elements.

For a Weil element over inertia the preceding result fixes the geometric sign. The embedding is injective, and the fundamental weight at $i$ distinguishes $\alpha_i^\vee(-1)$ from each $\alpha_j^\vee(-1)$ with $j\ne i$. Here the two signs are distinguished in characteristic zero, even if the residue characteristic is two. Thus `index_eq` forces $j=i$. The Weil projection identifies elements of degree zero with lifts of inertia. The resulting action fixes the dual root subgroups pointwise. Together with equivariance of the covering torus projection this gives `DualInertia`.
