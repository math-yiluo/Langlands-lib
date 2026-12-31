# Full rank of the connected centralizer in the ordinary case

`ZPair.fullRank` proves that the dual torus for **any** choice of maximal torus of the realization is self-centralizing in the ambient dual group. The point of the ordinary hypothesis is that the datum supplies a semisimple element $s$ in the ambient dual group itself. This is the torus comparison needed for the ordinary case of Kottwitz and Shelstad, *Foundations of twisted endoscopy*, §2.2, pp. 21–22.

## From matrices to maximal tori

The group-scheme theorem `semisimplePointMaximalTorus` tests semisimplicity in every representation. To pass from one closed embedding to this hypothesis, `spectralPowers` and `semisimpleInAll` specialize the spectral and exponential-polynomial argument of `JordanComponentsProof`. For the given semisimple matrix, take a finite set of units containing its eigenvalues. The spectral projectors $E_\lambda$ sum to the identity and are pairwise orthogonal. Over the exponential polynomials the matrix $\sum_\lambda [\lambda] E_\lambda$ is invertible, with inverse obtained by replacing $[\lambda]$ by $[\lambda^{-1}]$. Its specialization at $(a,b)$ is the $a$-th power for every natural $a$, independently of $b$.

The diagonal specializations lift to powers of the original point. The closed embedding thus gives a point over exponential polynomials by `exists_expPoly_point`. Injectivity shows that at $(a,0)$ its specialization is again the $a$-th power of the original point. Applying any representation and using `isSemisimple_of_expEval_pow` gives the required semisimplicity.

`intoTorus` applies this argument to the inclusion of the closure scheme of a connected algebraic matrix group. The scheme is smooth, affine and connected. The maximal torus containing the point is conjugate on complex points to the maximal torus supplied by `MatrixClosure.exists_isMaximalTorus` for any given maximal matrix torus. Taking matrices conjugates the element into the given torus.

## The two conjugations

Use `intoTorus` for a maximal torus from the ambient dual model, then conjugate that torus back to obtain a torus containing $s$. It is connected and commutative, so it lies in the identity component of the centralizer of $s$, the old dual group. It remains maximal there. By `matrixMaximalTorusConjugacy` inside the old dual group it is conjugate to the torus supplied by the realization. Both conjugations preserve self-centralization in the ambient group, which holds for the original ambient torus by the dual model.
