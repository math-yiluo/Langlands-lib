# Proof of separation by the square

`twistedSeparation` proves `TwistedSeparationStatement`. Write $M,N,B$ for
the matrices of $\iota(m),\iota(l),g$. Applying $\theta$ to the equation
$g\iota(l)=\iota(m)\theta(g)$ gives $\theta(g)\iota(l)=\iota(m)g$.
Together these equations imply $M^2 B=B N^2$. Thus
$Z=MB-BN$ satisfies $MZ=Z(-N)$. Polynomial induction gives
$f(M)Z=Zf(-N)$ for every polynomial $f$ over the base field.

The characteristic polynomial of $M$ and the polynomial $q(X)=\det(-X I-N)$
have no common root in $K$. Otherwise $z$ and $-z$ both satisfy the bound
about $1$, so the ultrametric inequality applied to $(z-1)+(-z-1)=-2$
gives a contradiction. Use a Bézout relation between these two polynomials,
evaluate at $M$ and multiply on the right by $Z$. Cayley–Hamilton kills the
first term. In the second term move $q(M)$ past $Z$ to obtain $q(-N)=0$.
This proves $Z=0$ without taking semisimple parts.

`twistedSeparation` now uses faithfulness to get $\iota(m)g=g\iota(l)$.
Comparison with the original equation gives $\theta(g)=g$, hence
$g=\iota(j)$ for some $j$, and injectivity gives the ordinary conjugacy
relation in $H$. Substitution gives the converse. For points $x,y$ with
the same image, apply this equivalence to $g=x_1^{-1}y_1$, $m=x_2$ and
$l=y_2$. The resulting $j$ satisfies
$(x_1\iota(j),j^{-1}x_2j)=y$, giving the fiber description.
