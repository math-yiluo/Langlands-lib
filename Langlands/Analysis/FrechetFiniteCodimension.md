# Closed ranges of finite codimension in Fréchet spaces

`isClosed_range_of_finite_cokernel` proves closedness of the range of a continuous real-linear map under the hypotheses of `frechetOpenMapping` and finite dimension of its algebraic cokernel. This is the closed-range argument used for coboundaries in Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, second edition, Lemma VII.3.3, printed p. 144.

Choose coordinates on the cokernel and an algebraic section. The section in these finite-dimensional coordinates is continuous. Adjoining it to the original map gives a surjective continuous linear map from the product of the original domain and the coordinate space. The open mapping theorem makes it a quotient map. The preimage of the original range is the original domain times the zero subspace of the coordinate space, which is closed.
