# Patching data for scheme torsors

Let $G$ be a group scheme over $S$ and let $U \xleftarrow{i} K
\xrightarrow{j} D$ be a diagram of $S$-schemes. `FppfTorsor.Patch G i j`
is the groupoid of triples $(P,Q,e)$ consisting of a $G_U$-torsor on $U$,
a $G_D$-torsor on $D$, and an isomorphism $e:i^*P\to j^*Q$ of $G_K$-torsors.
In applications $U$ is the complement of a divisor, $D$ the disc and $K$ the
punctured disc. The definition does not require that $K$ be a fibre product.

This is the explicit two-fibre product of the two restriction functors in
`TorsorPseudofunctor`. An arrow is a pair $(f,g)$ of torsor isomorphisms
satisfying $e' \circ i^*f = j^*g \circ e$. The square for the inverse follows
by cancelling the restricted isomorphisms. `Patch.fst` and `Patch.snd` are
the projections to the two pieces.

`restrictPatch G i j` sends a global torsor to its pullbacks on $U$ and $D$.
The comparison `restrictComparison` along each leg is the natural isomorphism
`pullbackComparisonNatIso` for the given composite to $S$. Composing the first
comparison with the inverse of the second gives the overlap isomorphism.
Its naturality gives the square for each restricted arrow.
`restrictPatch_e_comparison` records the resulting identity on the overlap.
No assertion of effective gluing for arbitrary diagrams is made here.
