# The rank sign on one pair of local Killing diagonals

`KottwitzRankSignLocalStatement` is an internal local comparison for a
connected reductive group $G$ over a nonarchimedean local field $K$ of
characteristic zero and the model $Q$ of a quasi-split inner-form
presentation. It asks for an orthogonal basis of each Lie algebra, with
Killing diagonals $a$ for $Q$ and $b$ for $G$.

Put $c(x)=-x$ for $x\ne 0$ and $c(0)=1$. Write $h(s,t)$ for
`KottwitzHilbert.normSign`, equal to $1$ if $x^2-sy^2=t$ has a solution
over $K$ and $-1$ otherwise. Write

$$
D(a)=\prod_i c(a_i),\qquad H(a)=\prod_{i<j}h(c(a_i),c(a_j)).
$$

The required bases satisfy

$$
D(a)=D(b)u^2\quad (u\in K^\times),\qquad
(-1)^{r(Q)-r(G)}=H(a)H(b).
$$

Here $r$ denotes split rank with the convention of `kottwitzRankSign`.
All affine hypotheses needed to form these Killing forms are included.

This formulation comes from `KottwitzRankSignHilbertStatement`. It allows
local basis choices, which can for instance respect a decomposition of a
Lie algebra. The product of the mixed and self-pair terms in the earlier
formula is $h(D(a),D(b))h(D(b),D(b))$. It is trivial under the stated
square-class condition. The binary norm test presents the quadratic Hilbert
symbol as in `LocalClassField.hilbertSymbol_eq_one_iff` and makes sense
in every universe. This file gives the statement only.
