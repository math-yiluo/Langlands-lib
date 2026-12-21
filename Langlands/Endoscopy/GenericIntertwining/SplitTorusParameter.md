# The parameter on root lines for a split torus

`SplitTorusParameterStatement` treats the split minimal Levi case of the
parameter comparison in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix
A.6, proof of Lemma A.6.1, pp. 153–155. Here reciprocity for characters
suffices for the central-character calculation.

Let $E$ be a local field in the common p-adic closure, $e$ the supplied
reciprocity family and $u$ an element of $W_E$ mapping to $-1$ under
`reciprocityUnits`. Fix an additive character, three classical Levi data
and a realized dual weight path on two signed steps. Assume **every**
absolute cocharacter lies in the split central lattice of the first Levi
$L$. Let a faithful frame realize this Levi on a subgroup $D.M$ of a
topological group. Assume that each of its rational cocharacters
$y:E^\times\to D.M$ is continuous. Take a continuous character $χ$ of
$D.M$.

There is a `PadicClassical.Parameter` for this path with split diagram
and with the following explicit data.

* For a weight $β$, set $α_i=β(e_i)$ for the coordinate axes $e_i$.
  The pair at $β$ is `characterPair` for the Weil character
  $w\mapsto χ(α(\operatorname{rec}(w)))$, with zero monodromy. The
  formula defines a family on the entire ambient function space.
  On a restricted absolute coroot it recovers exactly that coroot's
  character. Indeed the restriction of a lattice vector is its dot
  product on the full lattice. Thus these lines describe evaluation of
  the split dual torus parameter at the corresponding root characters.
* The torus value on every $y$ is $χ(y(-1))$. For any representation
  $π$ of $D.M$ acting by $χ$, the operator $π(y(-1))$ is multiplication
  by this torus value. This gives the central-action hypothesis of
  `PadicClassicalStatement`.

The character hypothesis includes a one-dimensional inducing character.
The result presupposes the frame and weight path. It gives no
classification of the irreducible representations of $D.M$, and does
not construct parameters for larger Levi subgroups.
