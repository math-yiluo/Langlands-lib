# Transport of a rational class to an unramified position

This is a derived step in the single root pair calculation of Halleck-Dubé,
Lemma 16.21, pp. 159–160. It relates the cocycle convention for rational
orbits to the fixed position test. It applies to any representative cocycle
trivial on inertia in the indicated centralizer chart.

Let $y$ be the starting Lie element and $y_c$ the endpoint of the class $c$.
In `CentralizerChart.adjust`, equality of cohomology classes gives an element
of the centralizer by which to multiply a chosen transporter on the right.
This preserves the endpoint and makes the cocycle of the adjusted transporter
exactly the prescribed $z$, embedded in the Levi. If $z$ is trivial on
inertia, the transporter descends to the inertia fixed field. In `descend`,
injectivity on Lie algebras checks the endpoint there, and restriction of the
chosen arithmetic lift identifies the image of $t^{-1}\varphi(t)$ with the
embedded value of $z$ on that lift.

Write $g$ and $g_c$ for the changes of coordinates taking $y$ and $y_c$ to
the common target. The element `transportPosition` is $w=g_c t g^{-1}$.
It fixes that target and thus belongs to the pinned torus. For
$D(x)=x\varphi(x)^{-1}$, direct multiplication gives
$$
w^{-1}D(g_c)\varphi(w)=g(t^{-1}\varphi(t))g^{-1}D(g).
$$
This identity keeps the cocycle on the left of the original defect, as
required when checking integrality.
