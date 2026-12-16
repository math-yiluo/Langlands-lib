# Lifting an algebra map with a bounded loss of precision

`Langlands.CommutativeAlgebra.AdicAlgHomLiftingStatement` concerns commutative
$R$-algebras $A,C$, an element $t\in R$ and integers $0\leq d<n$. Suppose

* $A$ is projective as an $R$-module and has an integral diagonal of exponent
  $d$ as defined by `HasIntegralDiagonal`,
* multiplication by the image of $t$ in $C$ is injective, and
* $C$ is separated and complete for $I=tC$.

For every $R$-algebra map $f:A\to C/I^{n+d}$ the assertion asks for a unique
$R$-algebra map $g:A\to C$ whose reduction modulo $I^n$ equals the composite
of $f$ with the quotient transition `Ideal.Quotient.factorPow`. Agreement is
required only at level $n$. Neither $C$ nor its reduction has to be a domain.

## Origin of the estimate

This internal statement is motivated by Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.5, printed pp. 43–44, the cartesian diagram and Lemma
3.5.2 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The paper asks for an isomorphism with prescribed reduction. The estimate
and uniqueness here come from the following algebraic approach to lifting.

Write the diagonal as $\sum a_i\otimes b_i$. For a linear lift $F$ of $f$
consider its defect $E(x,y)=F(xy)-F(x)F(y)$. The proposed correction $H$ is
given by $t^dH(x)=\sum_i F(a_i)E(b_i,x)$. Dividing by $t^d$ leaves $H$ in
$I^n$. The diagonal relation moves $x$ from $b_i$ to $a_i$ in the expansion
of $H(xy)$, cancelling the linear error in $F+H$. The quadratic terms are
of order at least $2n\geq n+d+1$, which explains the strict inequality on
$n$. For uniqueness, evaluating the diagonal under two maps that agree
modulo $I^n$ gives an element congruent to $t^d$ modulo $I^n$ annihilating
their differences. It is regular since it is $t^d$ times a unit. This
uniqueness is useful when the maps to be compared arise from an action of
a finite flat group scheme. This module states the lifting result.
