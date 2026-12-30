# Rational diagrams and strong correspondence

This is the geometric point formulation of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.8, p. 12,
and I.1.10, pp. 13–15, especially the lemma, part (i).

Work over a characteristic-zero field $F$ with algebraic closure $k$.
Let $S$ be the contracted product with its Galois action. The target point
$\delta$ is a fixed point of $S$ and the source point $p$ is given in the
rational chart for the twist $\alpha$. No rational origin of $S$ is needed.

## Diagram coordinates

`Simultaneous` uses the pinned pairs transported by $x^{-1}$ and $y^{-1}$.
The two equations exhibit $p,\delta$ in those pairs with one common torus
parameter $t$. The source origin $e$ preserves the pinning and the target
origin is its class in the contracted product. Thus the equations encode
semisimplicity, preservation of the pairs and the value condition (6).
Allowing all conjugators lets the two Borel pairs vary. The origin can
change by `Independent` without changing the conjugators.

`GraphDescends` is Galois invariance of the graph of the resulting morphism
of tori on $k$-points. Its two projections are the entire transported tori,
by surjectivity of the norm on geometric points. Consequently this single
condition expresses both the rationality of the tori and equivariance of
their map, conditions (4) and (5). Here the graph and the tori are smooth
closed subgroups, determined over the algebraically closed field by their
points. `Diagram` asks for such a choice of simultaneous coordinates.

## Strong correspondence

`D` consists of the pairs with strongly regular source (`RegularModel`)
and matching geometric classes. The match already requires a semisimple
expression on the target. `Relevant` means that this set is nonempty.
`RationalDiagramStatement` asserts that given the induced space, origin
independence, compatible geometric coordinates, Weyl compatibility and the
corrected Galois squares, every simultaneous realization of such a pair
has invariant torus graph. It follows that `D` and relevance can be tested
using diagrams. This result
makes no assertion that geometric matching alone suffices for singular
semisimple elements, or about topological closure.
