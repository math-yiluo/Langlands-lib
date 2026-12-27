# Rational points in a geometric class on the twisting fibre

`StableFibreStatement` gives the geometric comparison used in
Mœglin–Waldspurger, volume I, III.2.4, p. 327, after the untwisting
of III.2.3. It holds over a field $k$. The assertion uses
`SimultaneousTransfer.geometricConjugate`, conjugacy after passage
to an algebraic closure. For strongly regular points this is the
stable conjugacy relation used in `SimultaneousTransfer.Auxiliary`.
For other points the assertion concerns only geometric conjugacy.

Let $H$ be connected reductive, $D$ a torus, and $q:H\to D$
an fppf quotient with kernel the image of $i:G\to H$. The map
$j$ identifies the chart of a twisted space with the scheme fibre
of $q$ above $d$. Its equivariance is relative to the automorphism
$\theta$ defining the right action. In the inner chart this is the
automorphism of $G$ obtained by evaluating the adjoint action at
the chosen rational adjoint point.

For $x\in G(k)$ in the chart, every $h\in H(k)$ geometrically
conjugate to $j(x)$ has a unique expression $h=j(y)$ with
$y\in G(k)$ geometrically twisted-conjugate to $x$, and conversely.
Thus passage to the ambient geometric class adds no rational points
outside the fibre. The statement does not assume surjectivity of
$q$ on rational points or central generation over $k$. Those are
used for the comparison of rational orbits in `InnerOrbitStatement`.
