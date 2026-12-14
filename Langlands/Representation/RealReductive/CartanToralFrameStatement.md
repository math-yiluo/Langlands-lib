# Toral directions and diagonal coordinates

`Langlands.RealReductive.CartanToralFrameStatement` concerns a Cartan subalgebra and a root frame for a real reductive group. Write $L$ for the complexified Lie algebra and $H$ for the zero root space. Assume a family $\mu_k\in L^*$ separates the points of the center.

There is a basis $c_j$ of $H$ with one label for each direction. A label at $i$ has one of two forms.

* A root basis index $k$ gives $[c_j,b_k]=\delta_{ji}b_k$ for every $j$.
* A functional index $k$ gives $\mu_k(c_j)=\delta_{ji}$ for every $j$, with $c_i$ central.

For any real linear grading of the roots, if $T$ preserves the descending weight filtration and $x$ has strictly positive weights, all diagonal entries of $T\operatorname{ad}(x)$ in the root frame vanish.

This is a linear algebra consequence of the Cartan root space decomposition. The roots account for the quotient of $H$ by the central directions, and the extra functionals supply coordinates on the remaining directions. The diagonal identity follows from weight addition. Together they describe the toral part of the differential of upper triangular coordinates.
