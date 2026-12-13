# Commuting actions on representative functions

This module implements the Lie actions for the relative cohomology construction
in Wallach, *Real Reductive Groups I* (1988), §6.2, pp. 175–180, in the model
of `ZuckermanRepresentativeFunctions`. Let $\rho$ be a representation of
$\mathfrak g$ on a complex vector space $V$. Write $L$ for the left differential
on representative functions and $R$ for the right differential.

For $Y\in\mathfrak k$ and $X\in\mathfrak g$, `diagonal` and `twisted` are
respectively
$$
 (\pi(Y)f)(k)=(L_Y f)(k)+\rho(Y)f(k),\qquad
 (D(X)f)(k)=\rho(\operatorname{Ad}(k)X)f(k).
$$
The first is a Lie action since the left differential commutes with pointwise
application of an endomorphism. The second respects brackets by the adjoint
bracket identity.

For closure under $D$, `multiplier` first treats any coefficient $T(E(k)x)$
with values in endomorphisms of $V$. Multiplying $p(F(k)y)$ by this operator
amounts to applying the linear map $u\otimes v\mapsto T(u)p(v)$ to the orbit
of $x\otimes y$ in $E\otimes F$. The tensor product Lie action gives the product
rule `leftLie_multiplier_apply`. For $E$ the adjoint module and $T=\rho$, the
extra term is $-\rho([Y,\operatorname{Ad}(k)X])f(k)$. This cancels the pointwise
commutator, so $\pi(Y)$ commutes with $D(X)$.

Right translations commute with $\pi$ and transform $D$ by the adjoint action.
The right differential also commutes with $\pi$. For $X\in\mathfrak k$,
`twisted_sub_rightLie_apply` uses the relation between the two translation
differentials to obtain
$$
 ((D(X)-R_X)f)(k)=(\pi(\operatorname{Ad}(k)X)f)(k).
$$
This is a pointwise identity on representative functions. Identifying the two
compact actions on relative cohomology requires a further argument.
