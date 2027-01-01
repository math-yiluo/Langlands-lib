# Cocharacters of the endoscopic torus

`matrixFixedTorus` proves `MatrixFixedTorusStatement`. First, containment
of the images of two torus representations on complex points gives a
factorization of morphisms when the larger representation is closed.
Indeed, the standard representation identifies equality of matrices with
equality of points of the general linear group. The domain is a smooth,
hence reduced, torus over an algebraically closed field, so containment
on points gives the factorization by `SubgroupFunctor.exists_factor_of_algClosed_points`.

Apply this to $B$ and $A$ to obtain $j$. Closedness of $B$ and $A$
gives closedness of $j$, hence monicity. Every matrix of $B$ commutes
with the endoscopic element by the definition of the endoscopic dual
group. Injectivity of $A$ on points and detection of torus morphisms on
complex points give $r\circ j=j$. Thus cocharacters through $j$ are fixed.

Conversely, let $\nu$ be fixed. The image of $A\circ\nu$ commutes with
the endoscopic element and lies in the ambient dual group. It contains
the identity and is connected in the classical topology by
`isConnected_range_rationalMatrix` applied to the multiplicative group.
It therefore lies in the endoscopic dual group. The intersection
hypothesis puts it in the image of $B$. Applying the factorization once
more and cancelling the closed immersion $A$ gives the required
cocharacter of $U$.
