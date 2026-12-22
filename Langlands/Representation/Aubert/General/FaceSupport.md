# Support of sections under the inverse comparison

The term comparison for the normalized complexes of AGIKMS, Appendix B.1–B.2, evaluates the inner section at the identity. The following support calculation is useful when restricting these sections to an open cell.

Let $S\subseteq G$ be stable under left multiplication by $b(B)$, with $b$ the fixed Levi chart of a `FaceStage.Comparison`. Suppose a section $F$ of the ambient term at `face e s` vanishes whenever $ng\notin S$. Then `Comparison.component_inv_support` shows that the inverse comparison takes $F$ to a staged section $f$ vanishing outside $S$ as a function on $G$.

For $y\notin S$ and $z\in B$, one has $b(z)y\notin S$ by stability under $b(z^{-1})$. Evaluate the comparison at $g=n^{-1}b(z)y$. Injectivity of the equivalence on coinvariants shows that $f(b(z)y)(1)$ vanishes. By covariance in the coarse parabolic this is the nonzero half modulus at the Levi element times $f(y)(z)$. Varying $z$ proves the result.

`sectionLift` follows the inverse comparison by the map from the inner summand to the inner terminal quotient inside coarse induction. This applies a linear map pointwise, so `sectionLift_support` gives the same support bound for the resulting section.
