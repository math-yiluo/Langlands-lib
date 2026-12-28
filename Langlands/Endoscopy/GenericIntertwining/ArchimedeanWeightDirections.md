# Weight directions from split central evaluations

This module derives the signs required by `RelativeGrading.weights` from evaluations of Lie roots on a split central lattice. It uses the level characterization of positive weights in `ClassicalWeightPathProof` and the chamber test `WeylLift.mem_positiveDirections` in `ArchimedeanRootDirections`.

## Root data

Let $S$ be the initial parabolic pair, $L$ a classical Levi lattice and $H$ a map from the ambient integral lattice to the split Lie space of $S$. `ReadsRoots L H` means that for each positive absolute coroot $α$ with nonzero restriction there is an actual Lie root $γ$ of $S$ and a positive real number $r$ such that

$$γ(H(y))=r\langle α,y\rangle\qquad(y\in L.\mathrm{splitCenter}).$$

Only the values on the split centre are constrained. Additivity of $H$ is unnecessary for this sign calculation. The existence of the Lie roots is a hypothesis.

For each positive weight, choose a Lie root witnessing this identity using a positive absolute preimage. Extend to the opposite weights by negation. Standardness makes the two signs disjoint. `ReadsRoots.root_spec` gives the root and its evaluation identity on the entire signed support for a standard $L$.

## Three signs

`ReadsRoots.rays` assumes standard $L,M,N$, a `ClassicalWeight.Realizes` weight path for signed permutations $p,q$ between them, and compact lifts $a,b$ of the two steps between the parabolic pairs $S,U,V$. The following three level equations are required. Write $X_S,X_U,X_V$ for the regular elements.

$$
 X_S = H(L.\mathrm{level}),\qquad
 a.\mathrm{split}(X_U) = H(p^{-1}M.\mathrm{level}),\qquad
 a.\mathrm{split}(b.\mathrm{split}(X_V)) = H(p^{-1}q^{-1}N.\mathrm{level}).
$$

Standardness places each level in the corresponding split centre. Transport of centres puts the two pulled back levels in the initial split centre. The weight transport identities express evaluation of the transported weights at their levels as evaluation of the source weight at these pulled back levels. Each signed weight is positive precisely when its level evaluation is positive. Because the comparison scale is positive, normalization by `rootRay` gives the three direction tests and commutes with negation. This constructs `Path.Rays` without making a choice of grading degrees or trace scales.
