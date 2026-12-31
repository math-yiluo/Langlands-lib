# Convex subsets preserved by the maximal split torus

`ParahoricBuildingData.IsChartConvex` means that in every translated apartment
chart, the preimage of the given subset contains the affine segment between
any two of its points, with real parameter in $[0,1]$.

`ParahoricBuildingData.apartmentMap_mem_of_torus_invariant_convex` concerns the
reduced building over a nonarchimedean local field. Assume the apartment axioms
and bounded open stabilizers. Let $S$ be the distinguished maximal split torus.
If a nonempty subset $Y$ is stable under $S(F)$ and contains the segment between
any two of its points in each translated apartment, it contains the whole
apartment of $S$. No topological closedness of $Y$ is needed.

This is a consequence of Iwasawa decomposition, contraction by cocharacters
and the translation formula in the building. It allows one to recognize an
apartment inside a convex set using only the action of rational points.

## Finding a point in the apartment

Choose $y\in Y$ and a generic cocharacter of $S$. Iwasawa decomposition for
this cocharacter and its opposite gives
$$y=u a=w b,$$
where $a,b$ are points of the apartment and $u,w$ lie in the corresponding
unipotent groups. To obtain each expression, write $y$ as a translate of an
apartment point, choose a chamber whose closure contains that point and use
the chamber parahoric as the right factor. It fixes the point, and the
normalizer factor preserves the apartment.

Evaluate the cocharacter on a nonzero scalar whose powers tend to zero and
write $g$ for the $n$th power of the resulting torus element. Set
$k=gug^{-1}$ and $j=g^{-1}wg$. By contraction and openness of stabilizers,
for sufficiently large $n$ both $k$ and $j$ fix the midpoint $c$ of $a,b$.
Applying the same argument at $2n$ to $y$ and $a$ gives
$k(g^{-1}y)=g^{-1}y$ and $j(ga)=ga$. Consequently
$$ (kj)(ga)=gy,\qquad (kj)(g^{-1}b)=g^{-1}y. $$
These endpoints belong to $Y$. In the initial apartment $ga$ and $g^{-1}b$
have midpoint $c$ because $g$ acts by translation. Convexity in the apartment
translated by $kj$ gives $(kj)c=c\in Y$.

## Reaching every point

The apartment translation space is a quotient of the real scalar extension
of the cocharacter lattice. For each cocharacter $\nu$, evaluation on a
uniformizer realizes translation by the image of $-1\otimes\nu$. Torus
invariance gives every integral multiple of this displacement from any
apartment point already in $Y$. Interpolating between consecutive integers
using the floor of $-r$ gives the displacement represented by $r\otimes\nu$.
Tensor product induction gives all sums of such displacements, hence all
points of the apartment.
