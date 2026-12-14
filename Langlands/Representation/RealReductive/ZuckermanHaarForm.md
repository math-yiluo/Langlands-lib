# The Haar pairing on representative functions

For a sesquilinear form $B$ on a complex vector space $V$, `haarForm` pairs two representative functions by
$$\int_K B(f(k),g(k))\,dk$$
using normalized Haar measure. This internal construction requires no topology on $V$. Expanding both functions in finite coefficient bases proves continuity and integrability of the scalar integrand.

For an invariant Hermitian pairing, the integral is Hermitian and invariant for right translation by Haar invariance. The adjoint action commutes with complex conjugation on the complexified Lie algebra. Thus the original skew identity applied pointwise proves invariance for the twisted action.

For the diagonal action the additional term is left differentiation. Left translation of one argument transfers to inverse left translation of the other by a change of variables. To differentiate this identity, write a representative function as a coefficient of a finite module. Any linear functional applied to its left translates factors through a linear functional on the endomorphisms of that module. A finite decomposition into rank-one operators then reduces the derivative to the prescribed coefficient derivatives. Hermitian symmetry handles the conjugate-linear argument. The resulting skew identity for compact tangent vectors combines with the pointwise skew identity and extends to their complex span, using conjugation `compactConj` in the second argument.
