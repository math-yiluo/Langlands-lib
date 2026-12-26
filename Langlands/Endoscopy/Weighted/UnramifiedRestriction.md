# Restriction and equivariance on an unramified disc

For a finite unramified stage $K/F$ in the chosen separable closure, `galoisQuotient` restricts the absolute Galois action to $K$. This is a surjection onto $\operatorname{Gal}(K/F)$. The kernel is the fixing subgroup of $K$, hence is open and contains inertia. By Galois correspondence the stage covers this quotient in the sense of `UnramifiedStage.Covers`.

More generally, for any `UnramifiedSeries` with finite quotient $\pi$ onto $\Gamma$, the image of its arithmetic Frobenius lift generates $\Gamma$. Indeed each element of $\Gamma$ has a lift, and the series data give a natural power of Frobenius inducing the same element of the quotient and the same action on the embedded series. For any group element $g$ whose order divides $|\Gamma|$, `frobeniusHom` sends this generator to $g$ by the cyclic group universal property.

Suppose this group acts on a set and the series attached to $g\cdot a$ is obtained by applying arithmetic Frobenius to the coefficients of the series attached to $a$. The theorem `equivariant` proves equivariance after embedding the series in the separable closure and pulling back the action along `frobeniusHom` and $\pi$. It uses the common exponent above, then induction on that exponent. In the diagonal cover application the given element is the deck Frobenius at a closed point.
