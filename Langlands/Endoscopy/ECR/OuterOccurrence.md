# Testing for the outer representation of a product

Appendix C.2 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504v3) selects the fixed constituents with specified first and last general linear factors. Group these two factors as $H$ and write $K$ for the middle group. This module gives two ordinary tests for representations of $H\times K$. Their use with ordinary multiplicities is motivated by the restriction in Corollary C.4.2.

* `outerType K τ` accepts $B$ if $\operatorname{Hom}_H(\tau,B)$ is nonzero.
* `middleType τ π` accepts $B$ if the representation of $K$ on this space is equivalent to $\pi$. When $\pi$ is irreducible this implies the first test.

Both properties are invariant under equivalence by postcomposition. Suppose the product automorphism is $(\alpha,\beta)$ and $\tau$ has an involutive extension $A$ over $\alpha$. Then `outer_symmetric` proves that the first test has the same value on the two summands exchanged by any involutive extension $T$ over $(\alpha,\beta)$. An intertwiner $f$ into one summand gives $T f A$ into the other. The intertwining identities and the two involutions show that this new map intertwines. Injectivity follows from surjectivity of $A$ and injectivity of $T$. The construction works in both directions.

For locally compact totally disconnected Hausdorff groups and admissible irreducible $\tau$, `outer_fixed` identifies the first test on a fixed admissible irreducible with equivalence of its outer tensor factor to $\tau$. A mismatch forces the Hom space to vanish by `TensorPiece.absent`. For a match, `MiddleIdentification.equiv` identifies this space with the nonzero middle tensor factor. The same equivalence gives `middle_fixed`, identifying the second test with equivalence to that middle factor once the outer factor matches. These are tests on individual ordinary representations. No exactness of the Hom functor on a filtration is used.
