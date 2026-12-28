# The square of admissible embeddings

Let $d,e$ be two ordinary diagrams over the same pair of Lie algebra
points in $H$ and $G$. A `CompatibleComparison` consists of a
`TorusComparison` with target isomorphism $\varphi$, together with
an isomorphism $\psi$ of the two endoscopic tori commuting with their
inclusions into $H$. For the two admissible isomorphisms $f,f'$ it requires
$$\varphi\circ f=f'\circ\psi.$$

`nonempty_compatibleComparison` proves existence when $S$ is connected
reductive, $K$ is a separable closure and the pinned identification carries
roots and coroots in the sense of `OrdinaryContext.CarriesRoots`.

## Proof

Take the comparison from `RelativeChartTransport` and the isomorphism of
endoscopic charts representing the same centralizer. Both maps carry their
respective tangent coordinates to the new ones. Over $K$ the two
admissibility witnesses express $f,f'$ in pinned coordinates by a single
map $L$. Indeed the first map in those coordinates induces the specified
map on cocharacters, and the second agrees on all cocharacters of the split
torus, hence agrees as a morphism.

The normalizer argument adapts `comp_eq_comp_of_weyl` from
`Langlands.Endoscopy.TransferFactor.TorusTransportWeyl` to Lie coordinates.
Use the two endoscopic conjugators to express $\psi$ in pinned coordinates.
The result is induced by a normalizer element. The root and coroot
hypothesis allows `exists_normalizingPoint_comp_eq_of_coroots` to lift
its action through $L$ to a normalizer action for $S$. Conjugating back
gives an isomorphism $\eta$ with $\eta\circ f=f'\circ\psi$. Thus
$\varphi^{-1}\circ\eta$ is a normalizer action fixing the original tangent
coordinate, since the two admissible maps carry the endoscopic coordinates
to the target coordinates. By `RegularChart.normalizer_of_fixes` the action
is trivial. This proves the square over $K$, and faithful base change
reflects equality over the ground field.
