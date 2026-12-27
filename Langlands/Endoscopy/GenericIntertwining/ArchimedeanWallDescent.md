# Descending the scalar product identity

In the normalization problem of AGIKMS, Appendix A.6, p. 151, one can compare a pair of opposite unnormalized operators with a pair on finer inductions. This module develops the analytic part of that reduction. It applies to arbitrary pairs of smooth intertwining families on a complex line.

`CompactCurve` asks for meromorphic continuous-dual coefficients on compact-finite inputs, after flat transport to fixed pictures. Around each parameter it also asks for a punctured neighborhood where all those coefficients are continuous. Full `CurveRegularity` implies this property. The property passes to composites when the intermediate inducing representation is admissible, by the finite expansion of the intermediate vector.

A `PictureEmbedding` is a linear injection between fixed smooth pictures that preserves compact-finite vectors. Given two such injections $X,Y$, `Matches` asks for $YA(z)F=U(z)XF$ in those pictures on an accumulating set for each compact-finite $F$. Neither continuity of the injection nor a uniform set of comparison is required.

`Matches.propagate` proves this equality simultaneously on all compact-finite inputs in a punctured neighborhood of each parameter. Admissibility at the target of $A$ gives a finite expansion of $A(z)F$ with meromorphic coefficients. Thus even algebraic linear functionals on this vector yield meromorphic functions with the prescribed continuity at regular parameters. This allows testing after $Y$, applying the meromorphic identity theorem, and separating vectors in the target by continuous linear functionals.

`Matches.productTests` assumes compact curves in both directions and admissibility of both original inducing representations. It uses propagation for both squares, whose original comparison sets may be disjoint. If $V(z)U(z)$ is the reciprocal of the specified density times the identity throughout a punctured neighborhood, then $XB(z)A(z)F$ is the same multiple of $XF$ there. Injectivity and scalar testing give [`ProductTests`](ArchimedeanWallProductTests.md) in this order. This argument requires the scalar formula on the finer inductions as input.
