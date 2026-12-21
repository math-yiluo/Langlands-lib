# Sequence coordinates for a Lie hyperplane

Let $i:P\to Q$ be a geometric inclusion of pairs with the same group and identity group map. Assume each tangent curve of $Q$ lifts with its vector to $P$, and the Lie algebra of $Q$ splits as $i(\mathfrak p)\oplus\mathbf C Y$ for the element of a `WeightDenominator` $D$. These hypotheses are collected in `Hyperplane i D`.

For a $P$-module $W$, `algebraicLie` constructs a Lie action $A$ on all sequences in $W$. The internal construction uses the coordinates suggested by evaluating a coinduced vector on $1,Y,Y^2,\ldots$. Writing $S$ for deletion of the first entry, the formulas are
$$
(A_{i(x)+cY} f)_0=x f_0+c f_1,\qquad
(A_z f)_{n+1}=(A_z S f)_n+(A_{[Y,z]} f)_n.
$$
The recursion implements the commutation of $Y$ past $z$ and gives $A_Y=S$. Thus the bracket identity with $Y$ is automatic. In coordinate zero, bilinearity then reduces the general bracket identity to the given action on $W$. For coordinate $n+1$, expansion by the recursion and the derivation identity for $[Y,-]$ reduce it to the identity at $n$ applied to $(x,y)$, $([Y,x],y)$ and $(x,[Y,y])$.

This module treats the algebraic action before the restriction to finite vectors.
