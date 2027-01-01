# A motion fixing a wall pointwise

This module derives uniqueness and involutivity of the nonidentity motion
fixing a given wall pointwise from the invariant real inner product in
`FacetIwahoriHecke`. The linear part of a motion acts by a Levi Weyl element,
so distances between positions are preserved after passage to real
cocharacters. The proof evaluates these cocharacters on rational images
of characters using `realCocharacter_ratMap` from `FacetBernsteinHeight`.

Write a wall as the root level \(\alpha=b\), and choose \(z\) on the wall.
Suppose \(n\) fixes this wall pointwise and moves \(p\). Put
\(X=p-z,\ Y=np-z,\ A=\alpha(p)-b,\ B=\alpha(np)-b\).
The displacement \(d=BX-AY\) has zero root coordinate, so \(z+d\)
lies on the wall. Equidistance of
\(p,np\) from \(z\) and from \(z+d\) gives
\(\|X\|=\|Y\|\) and \(\langle X-Y,d\rangle=0\) in real coordinates.
Expanding yields \((A+B)\|X-Y\|^2=0\), hence \(A+B=0\).

A nonidentity motion moves some position since motions fix points outside
the apartment. For a fixed position \(p\), apply the identity just obtained
to a moved position \(x\) and to \(p+2(x-p)\). Affineness gives the identity
at \(p\) as well. Thus any such motion exchanges the two sides. A product
of two of them preserves sides and fixes the wall pointwise, so must be
the identity. Taking the same motion twice gives involutivity and then
uniqueness.
