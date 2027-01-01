# Comparing transporters of Levi subgroups in a parabolic double coset

`leviDoubleCoset` proves `LeviDoubleCoset`. Of the transport data it uses the
surjective map on Levi points and the conjugation identity.

## A product of two radical elements

Let $H$ be a common Levi in a Hausdorff topological group. The properties of
its radicals $U,V$ used in `normalizing_product` are that each is closed,
is normalized by $H$, and contracts under conjugation by positive powers of
some element of the center of $H$. In particular $H\cap U$ is trivial, since
conjugation by this element fixes every point of $H$.

Take $a\in U$, $b\in V$ such that $n=ab$ normalizes $H$. For $z\in H$ let
$c=nzn^{-1}\in H$. Then
$$
bzb^{-1}c^{-1}=a^{-1}cac^{-1}\in U.
$$
Conjugate by powers of the central element contracting $V$. The conjugates
remain in $U$ and converge to $zc^{-1}$. By closedness and trivial intersection,
$z=c$. Thus $n$ centralizes $H$. Conjugating $b=a^{-1}n$ by powers of the
central element contracting $U$ now gives $n\in V$ by closedness of $V$.
The contraction of $V$ fixes $n$, so $n=1$.

## Application to the charts

`radical_chart` obtains the contraction from the invariant cocharacter of the
chart. Its centralizer is the embedded Levi and the corresponding dynamic
unipotent subgroup is the chart radical. Apply `exists_central_contractingPoint`
to singleton compact sets. The same properties hold after conjugation.

Write $y=pxq$ with $p\in P_D$, $q\in P_C$. The semidirect product projections
give $p=ma$ and $q^{-1}=lb$ with $m,l$ in the respective embedded Levis and
$a,b$ in their radicals. Both $x$ and $y$ transport the Levi of $C$ onto the
Levi $H$ of $D$, so $yx^{-1}$ normalizes $H$. In particular
$$
a(xb^{-1}x^{-1})=m^{-1}(yx^{-1})(xlx^{-1})
$$
normalizes $H$. Apply the product result to the radical of $D$ and the
$x$-conjugate of the radical of $C$. The displayed product is the identity,
so $yx^{-1}$ lies in $H$. Taking a preimage in the Levi source of $D$ gives
the desired point.
