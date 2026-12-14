# A toral basis from two families of functionals

`Langlands.RealReductive.cartanToralFrame` proves `CartanToralFrameStatement`.

First take two families of forms on a finite-dimensional complex space whose common kernel is zero. By `Submodule.span_eq_top_of_ne_zero` their union spans the dual. Choose an independent spanning subset of the first family and extend it to a basis using the union. Transport the dual of this basis back across the evaluation equivalence and index it by the dimension of the original space. A basis form belonging to the first family receives a label from that family. Each other form receives a label from the second family. The vector dual to any such extra form annihilates the chosen independent subset of the first family, hence every member of that family.

Apply this construction to the zero root space $H$. For each root basis vector $b_i$, the first family takes the $i$-th coordinate of $[x,b_i]$. Write $x$ as a real Cartan vector plus $\mathrm{i}$ times another one using `exists_cartan_parts_of_mem_zeroRootSpace`. The root space equations then imply that this coordinate multiplies $b_i$ to give the entire bracket. If all the coordinates vanish, $\operatorname{ad}(x)$ kills the root basis, so $x$ is central. The restrictions of the given forms to $H$ supply the second family and separate the remaining vectors by hypothesis.

Finally, bracketing a strictly positive vector with $b_i$ gives weights strictly above the weight of $b_i$. An upper endomorphism preserves this strict bound, so the resulting $i$-th coordinate vanishes.
