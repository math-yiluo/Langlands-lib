# Polynomial identities on compact types in a Hom representation

Let \(K\) be a group with continuous inversion, let \(U,E\) be finite-dimensional
complex representations with continuous coefficients, and let \(V\) be admissible
in the sense of `IsAdmissibleGKModule`. Given an intertwiner \(L:U\to V\) and a
\(K\)-equivariant endomorphism \(T\) of \(\operatorname{Hom}(E,V)\),
`exists_monic_on_linHom` gives a monic polynomial \(p\) such that
\[
 p(T)(L\circ f)=0\qquad(f\in\operatorname{Hom}(E,U)).
\]
The maps \(f\) can be arbitrary linear maps. This is the algebraic step in
obtaining a polynomial for the smooth Hom Casimir on a fixed compact type.

The argument derives the result from admissibility and Cayley–Hamilton.
`uncurryIntertwiner` sends an intertwiner from \(W\) to
\(\operatorname{Hom}(E,V)\) to the intertwiner from \(W\otimes E\) to \(V\)
given by evaluation on simple tensors. Evaluating on all such tensors proves
injectivity. Take \(W=\operatorname{Hom}(E,U)\). The coefficients of \(W\)
and \(W\otimes E\) are continuous by `FiniteVectors.continuous_linHom` and
`HasContinuousFiniteOrbits.tprod`. Thus
`finiteDimensional_intertwiningMap_of_isAdmissible` makes the target of
uncurrying finite-dimensional, and hence also its source.

In `exists_monic_of_finite_intertwiners` the polynomial is the characteristic
polynomial of postcomposition by the operator on the finite-dimensional space
of intertwiners. Evaluation at each vector intertwines this postcomposition
with the original operator, so `map_aeval_apply_of_intertwines` transfers the
identity to all images. Apply this to the intertwiner \(f\mapsto L\circ f\).
