# The opposite root operator on coinduced sequences

Write $E=Y$ for the complement in a hyperplane inclusion $i$. The data `RootString` specify $F=i(x)$ and $i(H)$ with $[E,F]=i(H)$ and $[E,i(H)]=-2E$. On the coefficient module $W$, $x$ acts as zero and $H$ acts by a scalar $\mu$ with $\operatorname{Re}\mu<0$.

Assume the ambient Lie algebra is finite-dimensional. In the sequence model $A$ of `VoganHyperplaneAdjoint`, the operator `lower` is the action of $F$. Its zeroth coordinate vanishes, and
$$
(Ff)_{n+1}=(n+1)(\mu-n)f_n.
$$
This internal calculation uses `act_succ` to commute $E$ past $F$ and `act_weight` to compute the resulting action of $i(H)$. At the inductive step the increment in the coefficient is $\mu-2n$.

The coefficients are nonzero by the strict sign assumption. `undo` applies $E$ and rescales coordinate $n$ by the reciprocal coefficient. Diagonal rescaling commutes with the group action on sequences and therefore preserves finite vectors. The coordinate formula gives `undo_lower`, proving injectivity of $F$.

For finite-dimensional $W$, let $j$ be `axis` at zero and $p$ the counit. Then `undo` kills $j(W)$ and `lower_undo` gives $F\,\mathrm{undo}+jp=1$. Thus $F(A)=\ker p$ by `exact`. These splittings are linear on the underlying vector spaces.
