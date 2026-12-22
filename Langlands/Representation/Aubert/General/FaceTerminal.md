# Signed face map on terminal functors

This is the descent of the term isomorphisms in `FaceEdge` to the terminal quotients for the normalized complexes of AGIKMS, Appendix B.1–B.2. Let $C$ and $D$ be the inner and ambient families, with root sets $I$ and $J$. For `E : Comparison C D` write $r$ and $i$ for restriction and induction via the coarse parabolic in the given Levi coordinates. Assume the parabolic quotients in both families are compact, the ambient group is Hausdorff, and the coarse parabolic is closed.

With $T_C(k)$ the cokernel of the incoming differential at degree $k$ in removed-root coordinates, `Comparison.terminalMap` is a natural transformation

$$i\,T_C(k)\,r\longrightarrow T_D(|J|-|I|+k).$$

Restriction precomposes the inner diagram. Induction postcomposes it and preserves the short exact sequences needed for descent, by the exactness theorem for normalized induction and the fact that a change of group coordinates leaves the underlying maps unchanged. The comparison commutes with transitions by `edge_component`, so `SignedQuotients.faceDesc` applies.

For an inner index $s$ of size $k$, `into_terminalMap` computes the composite with the map from this summand. It is `faceSign E.e s` times the term isomorphism followed by inclusion of the face summand and projection to the ambient terminal quotient. This follows from the face descent formula by functoriality of induction.
