# Pullback of a torus projection

At the end of Mœglin–Waldspurger, volume I, III.2.2, p. 324, the
required torus is the fibre product of the original torus with the
source of the map constructed in (3). `TorusPreimageStatement` gives
the geometric and rational assertions used at this step.

Write $q:G\to D$ for that map and $i:T\to D$ for the map from the
original torus. Assume that $G,T$ and $\ker q$ are tori and that $q$
acquires a group section over an algebraic closure. The result works
for any $i$, including the closed embedding used in III.2.2.
The group scheme $P=G\times_D T$ and the kernel of its second projection
$f$ are tori. The geometric kernel is connected, and the projection
acquires a group section over the same closure. On rational points
$f(P(k))$ consists precisely of $t\in T(k)$ with $i(t)\in q(G(k))$.
The order of the two factors agrees with `SubgroupPreimage.projection`.
