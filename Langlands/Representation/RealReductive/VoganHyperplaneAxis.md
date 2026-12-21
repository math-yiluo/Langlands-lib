# Finite support for the hyperplane sequence model

Assume the ambient Lie algebra and coefficient module $W$ are finite-dimensional. Then `axis` places a coefficient in a single position in the coinduced sequence. The orbit stays in the finite-dimensional image of this inclusion.

The condition `Separates W i D` requires a tangent vector $i(x)$ acting on $W$ by a scalar $a$ and satisfying $[Y,i(x)]=cY$ with $c\ne 0$. Under this condition `finite_support` shows every coinduced vector has finite support. In particular, `killed_by_power` gives local nilpotence of $Y$, which acts by deleting the first coordinate.

For the proof, let $U$ be the group orbit span of the sequence. It is stable under the tangent vector by differentiation against all functionals vanishing on $U$. Precomposition with its action gives an endomorphism of $\operatorname{Hom}(U,W)$. By the weight formula of `VoganHyperplaneModule`, the $n$th coordinate projection, when nonzero on $U$, is an eigenvector with eigenvalue $a+nc$. These values are distinct and the endomorphism has only finitely many eigenvalues. This internal argument uses only a single tangent curve, so it does not require compatibility of the whole pair.
