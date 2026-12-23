# Hilbert restricted products of local packet representations

`RestrictedHilbertStatement` gives the analytic construction behind the restricted products of local occurrences used for the global discrete comparison in Arthur, Theorem 1.5.2 and (1.5.3)–(1.5.5), pp. 45–46, and Mok, Theorem 2.5.2 and (2.5.1)–(2.5.8), pp. 34–35. This internal formulation separates the construction of the representation from the determination of the packets and their multiplicities.

Let $A$ be a second countable locally compact Hausdorff topological group and $I$ a nonempty index set. `UnitaryFactors` assigns a complex Hilbert space, continuous isometric representation of $A$ and unit vector $e_i$ to each index. In the adelic application one pulls the local actions back by the projections. The required uniformity is local in $A$. Near each $g$, all group elements fix $e_i$ outside a common finite set of indices.

`Family` indexes elementary tensors by tuples $x$ with $x_i=e_i$ almost everywhere in the sense of all but finitely many indices. `move` acts simultaneously on all entries. The conclusion gives a `Product`, a Hilbert space with a continuous isometric representation and a family of vectors $v(x)$ with dense linear span satisfying
$$
\langle v(x),v(y)\rangle=\prod_i\langle x_i,y_i\rangle,\qquad
\rho(g)v(x)=v((\pi_i(g)x_i)_i).
$$
Only finitely many factors in the pairing differ from one. No irreducibility or trace class assertion is included.
