# Moving a frame to the middle-unit chart

This module derives a unitary transformation from the pivot of
`HermitianUnitaryPivot` and applies `exists_unit_finiteShear` to its middle
coordinate. Write the pairing as
$\sigma(x)ax'+\sigma(y)z'+\sigma(z)y'$ with $\sigma(a)=a$.

Over a commutative rational base algebra, take scalars $r,s$ and an element
$t$ commuting with $a$ and satisfying $\sigma(t)=-t$. The isometry
`frameInterchange` swaps the two hyperbolic coordinates. Conjugating the
pivot with parameters $r\cdot 1,1,q$ by this interchange gives `frameShear`,
where $q=-r^2a/2+sta$. The skew term cancels in $q+\sigma(q)$, giving
$-r^2a$ as required for `framePivot_pair`. The last coordinate stays fixed
and `frameShear_middle` computes the middle one as

$$y-rax-\tfrac12r^2az+staz.$$

For an algebra finite free over the finite adeles of the rationals, assume
$a$ is a unit and $t$ a central skew unit. If the determinants of left
multiplication by $x,y$ are coprime, `exists_frameUnitary_middle` gives
an isometry taking $(x,y,z)$ to a frame with invertible middle coordinate.
Multiplication by $-a$ changes the first determinant by a unit. Thus the
finite-adelic shear lemma applies to the regular representation of
$-ax,y,az,t$, and invertibility of the resulting operator is equivalent
to invertibility of the displayed element.
