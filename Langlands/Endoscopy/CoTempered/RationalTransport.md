# Standard parabolics in a chart

The concrete parabolics, Levis and radicals are the inverse images under the inverse of the chart. Natural isomorphisms transport normalized induction and Jacquet restriction. Pullback reflects finite length by surjectivity and exactness by equality on linear maps.

## The standard family

Write $e:X\to G$ for the chart isomorphism. For a subset $I$ of the simple roots, apply `comap_decomposition` with $e^{-1}$ to the rational standard triple. Normalization of the radical is preserved by inverse image. Trivial intersection follows by injectivity, and the Levi projection on rational points, transported back to $G$, supplies the first factor of the product decomposition. The radical is closed by continuity. The restriction $e_I$ of $e$ identifies the two Levis.

Assume the concrete group is locally compact and nonarchimedean. The natural isomorphisms `jacquetIso` and `inductionIso` are
$$
e_I^* r_{P_I(G)}\simeq r_{P_I(X)}e^*,\qquad
 e^* i_{P_I(G)}\simeq i_{P_I(X)} e_I^*.
$$
They use `Aubert.General.GroupTransport` with the membership equivalences `mem_standard`. Its transport of the closed radical's Haar modulus identifies the half twists. This concerns normalized functors throughout, including the extreme subsets.

`finite_of_equiv` first composes pullback with each rational functor and transfers the preservation statements along these isomorphisms. Output pullback reflects finite length because the group map is surjective and reflects short exactness because it keeps the linear maps. The induction output can live in a larger universe than its input. Applying this argument to `canonicalStandardParabolicFiniteLength` gives `standardFinite`, hence `concreteOp` is the actual alternating operator on $G$ with the same indexing. The carrier universe `max (u+1) v` is stable under induction.

`innerIso` also compares the pullbacks for $e$ and $y\mapsto e(xyx^{-1})$ using the action of $e(x^{-1})$. This supplies the correction for a conjugated choice of standard coordinates. All these constructions are internal consequences of the rational chart and normalized group transport.
