# Primitive characters on a principal congruence layer

`kpPrincipalAdditiveCharacter` proves `KPPrincipalAdditiveCharacterStatement`.
Let an integral domain $O$ embed in a field $F$, and suppose the annihilator of
$O$ under $(y,a)\mapsto\Phi(ya)$ is exactly $O$ for an additive character $\Phi$
with values in $\mathbb C^\times$. For every nonzero $t\in O$ the formula
$\psi(\bar a)=\Phi(a/t)$ gives a primitive character of $O/(t)$. On a matrix
$x\in K(t)$ of size $r+1$, the character `PrincipalLayer.whittaker` formed
from $\psi$ equals
$$
\Phi\left(\sum_{i=0}^{r-1}x_{i,i+1}/t^2\right).
$$

This is an elementary conversion between the field character and the finite
character in `KPPrincipalWhittakerBound`. The proof evaluates the formula on
chosen representatives. Changing a representative adds an element of $O$ to
the argument of $\Phi$, so the formula is well defined and additive. A trivial
multiplicative shift by $\bar a$ forces $a/t$ into the annihilator of $O$,
so $t$ divides $a$. Finally write $x=1+tX$. The trace against the shift matrix
sums the first superdiagonal of $X$ modulo $t$, and division by $t$ gives the
stated field formula.
