# Multiplicity one for a restricted root with a compact fixed vector

Let $P$ be minimal and $\alpha$ a restricted root. A normalized triple
$(H,E,F)$ is `IsFixed` if its positive vector commutes with the compact
centralizer of the split part. A nonzero fixed vector of weight $\alpha$
can be scaled to such a triple. The property of having a fixed vector is
preserved under negation of the root by applying the Cartan involution.

`IsFixed.zero_weight` gives $[E,z]\in\mathbb R E$ for each weight-zero $z$.
Indeed $z+\theta z$ belongs to the compact centralizer and $z-\theta z$
belongs to the split Lie algebra by minimality.

For $y$ of weight $\alpha$, put $u=[E,y]$. Applying the preceding result
to $[F,y]$ and expanding by Jacobi gives
$$2y+[F,u]=cE.$$
Now $u$ has weight $2\alpha$ and $[E,u]=0$ since $3\alpha$ is absent.
Bracketing the displayed equation with $E$ gives $2u+4u=0$. Thus $u=0$
and $y=(c/2)E$, as proved in `IsFixed.spans`. In particular every
normalized triple for the root is fixed. `double_eq_bot` then follows
from `double_root_bracket`, since two vectors in the line commute.

This is an internal rank-one argument from the normalized triple relations
and the bounds on multiples of a restricted root.
