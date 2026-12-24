# Inflating a gauge system

`GaugeInflation` constructs the absolute cocycles and sign characters used in Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.8, Proposition 2.8.1. It treats a tower $F\subset K\subset E$ with $K/F$ finite Galois and the torus split over $K$. In the application $E$ is a separable closure.

`restrictDualEquiv` precomposes characters with extension of cocharacters. The latter map is bijective by `cocharacterLattice.towerExtension_bijective`. Both directions are continuous because each output coordinate evaluates a single input coordinate. Compatibility with the Galois action follows from `towerExtension_galois` applied to the inverse automorphism, as required for the contragredient action.

`exists_inflated_cocycle` restricts both automorphisms to $K$ and applies the inverse dual isomorphism to the value of the given cocycle. Local constancy follows from continuity of restriction to a finite normal subextension. The isomorphism detects normalization and the cocycle identity. The same argument with squares shows that any cocycle with the specified finite coordinates has square one if its finite counterpart does.

For a two-torsion cocycle $t$, `signEvaluation` evaluates a continuous circle-valued character at $t$. The result is a complex unit of square one, and evaluation at a fixed point is continuous. Applying this construction in every gauge gives `exists_absolutePushouts` for a coherent Tits system.
