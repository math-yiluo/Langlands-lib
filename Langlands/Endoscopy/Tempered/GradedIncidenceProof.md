# Transversality and contraction for the graded incidence test

`Langlands.Endoscopy.Tempered.gradedIncidence` proves
`GradedIncidenceStatement`. Write $B$ for the subspace of $Y$ defined by
$y_{ij}=0$ whenever $l_j<l_i$, and put $d=[x,-]$. Thus $B$ includes
all entries allowed by $Y$ within the diagonal blocks.

First prove $dY+B=Y$. A vector $v$ in the left annihilator satisfies
$dv=0$ by skew-adjointness and left nondegeneracy, so $v$ is block lower
triangular. To see that $B$ separates all such vectors, impose the
vanishing of lower entries one at a time. With no constraints this is
left nondegeneracy. Suppose the next entry has weight
$c=s^{2(l_i-l_j)}$ with $l_i>l_j$. If $y$ satisfies the previous
constraints then $a(s)\cdot y-cy$ satisfies the new one as well.
By invariance, $(a(s)^{-1}\cdot v-cv)$ annihilates every such $y$.
This difference is still block lower triangular, so induction gives
$a(s)^{-1}\cdot v=cv$. On the lower blocks
the weights of $a(s)$ have norm at most one. Multiplication by $c$ makes
their norms strictly smaller than one, so $v=0$. The dimension formula
for the orthogonal complement with the two arguments exchanged now gives
the claimed sum.

For the local conjugation map
$(m,b)\mapsto e(m)^{-1}\cdot(x+b)$ on $Y\times B$, the strict derivative
at zero is $(m,b)\mapsto dm+b$. In the ambient matrix algebra the map
agrees near zero with $\exp(-m)(x+b)\exp(m)$. The product rule gives
$-mx+b+xm$ and the subspace embedding recovers the derivative in $Y$.
The ultrametric inequality makes the entrywise supremum norm
submultiplicative. Finite dimensionality over the complete field $F$
gives completeness of the spaces used here. The strict derivative is
surjective by the sum proved above, so the map sends the neighborhood
filter of zero to that of $x$. Thus every element near $x$ is conjugate
to an element of $x+B$.

If the closure contains $x$, take a point of the ray in this neighborhood.
Put $t=s^n$ for its exponent $n$. After conjugating, the entries below
the diagonal blocks of $t^2(g\cdot X)$ agree with $x$. Acting on
$g\cdot X$ by $a(t)$ gives the prescribed entries because the only
nonzero entries of $x$ have degree one.

Conversely write $g\cdot X=x+z$ with $z\in B$. Then
$t^2 a(t)^{-1}\cdot(g\cdot X)=x+t^2 a(t)^{-1}\cdot z$. For $l_i\le l_j$
the multiplier on $z_{ij}$ is $t^{2+2(l_j-l_i)}$, which tends to zero
even for $l_i=l_j$. The remaining entries of $z$ vanish. Entrywise
convergence gives convergence of the sequence of ray points to $x$.
