# Outgoing edges of the signed cut differential

`Langlands.Aubert.CutComplex.nextIndex` inserts one new cut into a set of size $k$ and records its size $k+1$. For a vector $x$ supported at a single $s$, `Diagram.degreeDifferential_single` gives

$$
d_k(\iota_s x)=\sum_{i\notin s}\operatorname{sign}(s\cup\{i\},i)\,
  \iota_{s\cup\{i\}} D(s\subseteq s\cup\{i\})(x).
$$

At target coordinate $t$, the step for $i$ is zero unless $i\in t$ and $t\setminus\{i\}=s$. This eliminates the indices in $s$ from the sum, and for each remaining index gives a single vector in the indicated coordinate. This argument also covers an empty set of outgoing edges.

In `Langlands.Aubert.General.Complex`, `summandInclusion` and `edgeMap` denote the equivariant inclusion and the transition morphism of the actual induced Jacquet terms. `summandInclusion_degreeMorphism` gives the same formula as an equality of morphisms by evaluating the finite sum on a vector. This is a calculation from the signed complex used for AGIKMS, Appendix B.1–B.2, useful for comparing the complexes of a Levi and an ambient group.
