# Maps into a face of the signed cut complex

`CutComplex.SignedDegrees` records terms, transitions, finite direct sum presentations of the degrees and arrows with the signed outgoing expansion. The structure does not require a square-zero axiom. `SignedDegrees.map` applies an additive complex-linear functor to all this data.

Let $e\colon I\hookrightarrow J$ be an embedding of finite ordered types, $d=|J|-|I|$, and $f(s)=(J\setminus e(I))\cup e(s)$. The embedding need not preserve order. `SignedDegrees.faceMap` takes maps $a_s\colon A_s\to B_{f(s)}$ to the degree map

$$
 A^k\longrightarrow B^{d+k},\qquad
 \sum_{|s|=k}\operatorname{faceSign}(e,s)\,\iota_{f(s)} a_s \pi_s.
$$

`inc_faceMap` computes this map on one summand by orthogonality of the projections and inclusions. If the $a_s$ commute with the transitions, `diff_faceMap` proves that this degree map commutes with the signed arrows, using the original target differential in degree $d+k$. Indeed `faceEdges` reindexes the outgoing sum by $i\mapsto e(i)$, and `faceSign_insert` equates the two coefficients. `faceMap_naturality` lifts commuting squares on summands to a commuting square of the degree maps.

This is an internal construction for comparing the signed complexes used for a Levi and its ambient group in AGIKMS Appendix B.1–B.2.
