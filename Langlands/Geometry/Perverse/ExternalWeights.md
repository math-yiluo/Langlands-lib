# Weight bounds on the external square

`WeightAmplification.squareBoundsOfDual` deduces `SquareBounds` from compatibility of Weil realization with Verdier duality. This is the equal-factor argument from Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), formulas (5.1.14.1) and (5.1.14.1*) on pp. 128–129, in the form needed for Proposition 5.3.1. Here the bounds use a fixed embedding and real thresholds.

Suppose $f,g:Y\to X$ have a common section $d$. For a mixed Weil complex $K$, pullback and the tensor estimate show that an upper bound $v$ on $K$ gives the bound $2v$ on $f^*K\otimes g^*K$. Conversely, pull back along $d$. Both pullback composites are isomorphic to the identity, so the tensor comparison gives the bound $2v$ on $K\otimes K$. Apply `reflectSquare`.

For the arithmetic external square take the two projections and the diagonal. The isomorphisms `realizationTensorRight` and `weilRealizationUpperStarIso` identify the realization of the external square with the tensor just treated. This proves the upper comparison. For the lower comparison use the assumed duality isomorphism, the mixedness of the Weil dual from `mixedDual`, and `externalDualIso` to apply the upper comparison to the arithmetic dual with threshold $-v$.
