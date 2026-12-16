# Evaluation on a branch of a fixed Weil restriction

Ngô, *Le lemme fondamental pour les algèbres de Lie*, printed p. 49,
Proposition 3.8.2, describes the finite type Néron model by diagonal fixed
points on the normalized cameral cover. The subgroup of the torus fixed by
the inertia image enters Proposition 3.9.7 on p. 53. This module constructs
the homomorphism between the corresponding point functors by evaluating at
a point of the cover. It works over arbitrary commutative rings.

Let $B$ and $K$ be $R$-algebras and $W$ a group acting by $\rho$ on $B$ and
by $\tau$ on an abelian group $X$. Fix $H\le W$ and an $R$-algebra map
$p:B\to K$ with $p\circ\rho(w)=p$ for $w\in H$. For any $K$-algebra $A$
with compatible $R$-structure, `branchPoint p A` sends $b\otimes a$ in
$B\otimes_R A$ to $p(b)a$ in $A$. `branchPoint_act` checks by tensor
induction that the map is unchanged by acting on the first factor by $H$.

The group `fixedTorusPoints τ H A` consists of homomorphisms $X\to A^\times$
fixed under precomposition by every element of $H$. Thus it keeps the full
fixed subgroup, including any components. `neronEvaluation ρ τ H p hp A`
composes each equivariant $\chi:X\to(B\otimes_R A)^\times$ with the map on
units induced by `branchPoint`. Indeed, for $w\in H$ the equivariance
identity for $\chi(\tau(w)x)$ and `branchPoint_act` give exactly the fixed
condition on the result. Tensor induction also proves compatibility with
every map of test $K$-algebras, giving `neronEvaluation_naturality`.

For the geometric disc the specialization of interest takes $K$ to be the
residue field, $B$ the normalized cameral algebra, $p$ a chosen closed point
and $H$ the image of inertia at the corresponding lift. The construction
here takes the invariance of $p$ as a hypothesis.
