# Pairing the quotient of the splitting and matching classes

For an ordinary quasi-split group, Langlands–Shelstad, *On the definition
of transfer factors*, §§2.3, 3.1, 3.2 and 3.4, use a splitting class
$\lambda(T_{\rm sc})$ and a matching invariant $\operatorname{inv}$.
This module combines the two corresponding factors as defined in
`TransferFactor.SplittingInvariant` and `TransferFactor.Invariant`.
The base field is nonarchimedean local and $K$ is a separable closure.

`TransferFactor.IsSplittingClass` records the conditions in `IsDeltaIValue`
on a class $x$ before pairing. They are rationality of the splitting, the
$a$-data condition, and existence of data on the preimage torus with the
specified values on roots pulled back from $T$, giving $x$ as the splitting
invariant. All these conditions are retained even when no such class exists.

Let $e$ be a dual torus embedding and assume the hypotheses of
`DualTorusEmbedding.fixedScRestriction` on the action and the coroot image.
Write $s_{\rm sc}$ for this fixed point. By equality of the underlying
characters, the point in the definition of $\Delta_I$ must be $s_{\rm sc}$.
Thus `isDeltaIValue_iff` identifies its values with the pairings
$\langle x,s_{\rm sc}\rangle$ for splitting classes $x$.
`exists_isDeltaIValue_iff` uses local duality to reduce existence to that
of a splitting class.

`isDeltaI_mul_isDeltaIIIOne_iff` proves that $v$ is a product of values of
$\Delta_I$ and $\Delta_{III_1}$ exactly when there are a splitting class $x$
and a matching class $y$ with
\[
  v=\langle x/y,s_{\rm sc}\rangle.
\]
Here $x/y$ denotes the group operation with $y^{-1}$ in
$H^1(F,T_{\rm sc})$. The inverse is the one in §3.4.
`LocalDuality.hasTorusValue_div_iff` applies the character of cohomology
from torus duality to this quotient and proves both directions, including
recovery of the individual values. This identity concerns the relations
defining the two factors and needs no choice of class or default value.
