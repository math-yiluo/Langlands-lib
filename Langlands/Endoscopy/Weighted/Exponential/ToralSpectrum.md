# Extending the exponential disk bound from maximal tori

Let $G$ be connected reductive over a complete nontrivially normed field $F$, with $\|p\|_F<1$. The lemmas in this module give a density argument for the group side of the local exponential theorem. They isolate the passage from rational maximal tori to all topologically unipotent points.

For a continuous family of matrices $M(g)$ over an algebraically closed normed field $K$ and a closed subset $S$ of $K$, `ToralDensity.of_tori` tests whether every eigenvalue lies in $S$. Suppose the condition holds on the images of all topologically unipotent points of rational maximal tori. By `isClosed_spectrum` and `isOpen_topUnipotent`, the set of topologically unipotent $g$ violating the condition is open. If it were nonempty, `exists_mem_torus` would give a point $j(t)$ in that set for a rational maximal torus $j$. By `of_map`, $t$ itself is topologically unipotent. This contradicts the torus hypothesis.

`ToralDensity.root_bound` applies this result to a representation of $G$ after extending matrix entries to an algebraically closed ultrametric normed extension $K$ of $F$. The conclusion for each eigenvalue $z$ is

$$\lVert z-1\rVert^{p-1}<\lVert p\rVert_F,$$

assuming that same inequality on all the indicated torus points. Indeed, this set of $z$ is the inverse image under $z\mapsto (z-1)^{p-1}$ of an open ball at zero. In an ultrametric field that ball is closed as well. Continuity of the matrix family follows entry by entry from `MatrixRepresentation.continuous_rationalMatrix_entry` and continuity of the algebra map.
