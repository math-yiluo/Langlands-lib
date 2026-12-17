# A simultaneous split example at every integral depth

Use the simply connected split datum `AOne.based` with weight lattice
$\mathbf Z$, roots $\pm 2$ and coroots $\pm 1$. Use its trivial action and
the torus Levi. `doubling` is the rational homothety by $2$ on both the
character and cocharacter spaces. `point x` is the linear map from the
weight lattice sending $1$ to $x$.

`AOnePairStatement` takes two nonarchimedean local fields $F,L$ with
`FieldFrame` coordinates in the same finite field $k$ and any integer $n$.
The hypothesis is $\operatorname{char} k\ne 2$. It states equality of the
residue cardinalities, character indices $2$ and $1$ in that order,
`GoodPrime` at the common residue characteristic and the coefficient
`AOne.value doubling` equal to $2$. In particular this tests the direction
of the ambient index divided by the Levi index in Halleck-Dubé, *The weighted
fundamental lemma for non-split groups*, Notation 17.8 and Theorem 17.9.

For each field, with its own uniformizer $\pi$, `Realizes` gives the units
required by `toralTransport`, the image of `point` at $\pi^n$ equal to
`point` at $2\pi^n$, and the respective `HasToralLabel` assertions
$$
  [(n,\operatorname{point}(1))],\qquad
  [(n,\operatorname{point}(2))].
$$
In particular both actual vectors are regular. In residue coordinates
the statement also gives the required units and the equality taking the
first list to the second by `transportLabel`. The labels use
`FieldFrame.splitGrading` and the recursion of `ToralLabel` motivated by
Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées*, §7.1, pp. 1809–1811. The example concerns the toral
comparison and coefficient before orbital integration. There is no
restriction relating the characteristics of $F$ and $L$ themselves.
