# Norms of coefficients in finite products of trace identities

`kpTraceProductNorm` proves `KPTraceProductNormStatement`. For a finite set of places $V$ take complex functions $L_v$ and $R_{v,i}$ on sets $X_v$ with finite index sets $I_v$. Suppose each $L_v$ has a nonzero value and every expansion $L_v=\sum_i a_i R_{v,i}$ satisfies $\sum_i|a_i|^2=1$. Assume an identity for all choices of the arguments,
$$
\prod_v L_v(x_v)=\sum_{j\in\prod_v I_v}m_j\prod_v R_{v,j_v}(x_v).
$$
Then there are expansions $L_v=\sum_i c_{v,i}R_{v,i}$ with $\sum_i|c_{v,i}|^2=1$, and $m_j=\prod_v c_{v,j_v}$. In particular $\sum_j|m_j|^2=1$.

`kpTraceProductIsolation` further proves that for natural multiplicities exactly one tuple $j$ occurs, with multiplicity one. There are scalars $z_v$ of absolute value one with $\prod_v z_v=1$ and $L_v=z_v R_{v,j_v}$.

## Derivation

This is the finite product argument for trace comparisons where the local norm condition can be supplied by an elliptic pairing. Fix all but one variable at nonzero values of the corresponding $L_v$, divide by their product and group by the remaining local index. This gives a local expansion with coefficient vector $a$. If $b$ represents a relation among the local functions, $a+b$ and $a-b$ also give expansions. The parallelogram law forces $b=0$.

Expand the product of the local expressions and subtract the given identity. In this relation, replace the functions at one place by the indicators of any prescribed local index. The relation persists because grouping the terms at that place gives a local relation with zero coefficients. Induction replaces every factor by an indicator, extracting each coefficient and proving the factorization. Distributing the product of the local sums of squares gives the global norm formula.

A nonzero natural coefficient must now be one, and all others must vanish. Each factor for the surviving tuple has absolute value at most one, so their product being one forces each to have absolute value one. The local norm condition then makes every other local coefficient zero. The product constraint on the phases alone does not determine the individual phases.
