# Linearizing a tame action on weighted polynomial coordinates

Let a finite group $\Gamma$ act by algebra endomorphisms $\rho_g$ of a
polynomial ring over a field $k$ on finitely many variables of positive
integer weights. Assume $|\Gamma|$ is invertible in $k$ and `PreservesWeights`,
meaning that the action preserves each weighted homogeneous piece.
For $L$ the ordinary linear component, `PreservesWeights.linearize` gives
an algebra automorphism $e$ with $e(X_i)$ of the original weight,
$L(e(X_i))=X_i$, and
$$
 \rho_g(e(X_i))=e\big(L(\rho_g(X_i))\big).
$$
Thus the transformed variables have a linear action with the original
linear terms.

The construction averages the linear projection, setting
$$
 P(f)=|\Gamma|^{-1}\sum_{a\in\Gamma}
       \rho_{a^{-1}}\big(L(\rho_a(f))\big).
$$
Right multiplication permutes the index set and proves equivariance.
Taking linear terms preserves weighted homogeneity, so $P$ does as well.
Every $\rho_g(X_i)$ has zero constant term by positivity. Consequently
`GradedSubstitution.linear_subst` gives $L\rho_g L=L\rho_g$. Applied
inside the sum this gives $PL=P$. Applied outside each summand it gives
$LP=L$ after cancellation and division by the group order.

Now $y_i=P(X_i)$ defines a substitution tangent to the identity, hence
bijective by `Tangent.bijective`. This substitution agrees with $P$ on
linear forms, as seen by polynomial induction after projecting onto the
linear component. Equivariance and $PL=P$ give the displayed identity.
