# Product mass relative to ambient mass on orbit rectangles

`HasOrbitRectangleScale` records a positive finite number $r$ and one orbit
rectangle with measurable ambient and base sets $R,O$ and stabilizer side $E$
satisfying
$$
  \kappa(E)\,\xi(O)=\mu(R)\,r,\qquad 0<\mu(R)<\infty.
$$
`IsOrbitRectangle.hasScale` computes this number by division for a rectangle
with positive finite ambient and product masses. If every such rectangle
satisfies $\mu(R)v=w\,(\kappa(E)\xi(O))$, the lemma
`HasOrbitRectangleScale.mass_eq` substitutes the witness and cancels the
ambient mass to give $v=w r$. The definition alone makes no uniqueness claim.

`IsOrbitRectangle.prod_subgroup` extends the product construction of
`OrbitRectangle` to two homomorphisms $j,l$ from the same group $K$.
Use a subgroup $C$ in the second ambient factor with projection $q$.
The new ambient and base sets are $R\times C$ and $O\times q(C)$, and the
new stabilizer side is $E\cap l^{-1}(C)$. Indeed, for any lift $y\in C$ of
a point of $q(C)$, membership of $l(k)y$ in $C$ is equivalent to membership
of $l(k)$ in $C$. Thus the second condition can be imposed on the original
stabilizer coordinate without splitting $K$. `hasScale_prod_subgroup` uses
product measures on the ambient and base spaces and a single measure on $K$
to compute the resulting scale under the indicated mass bounds.
