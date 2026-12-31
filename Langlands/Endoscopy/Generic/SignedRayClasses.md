# Rational twisted classes in a scaled exponential chart

`SignedRayClassesStatement` separates geometric matching from the choice of rational transporters in [the signed ray comparison](SignedRayRows.md). It applies at a single nonzero scale $c$ over a proper complete ultrametric field $E$ of characteristic zero. Let $G=\mathrm{GL}_n(E)$ and let $\theta$ be an involutive automorphism. A group $H$ maps onto the full fixed subgroup, and an $H$-set $T$ embeds by $i$ into the matrices equivariantly for conjugation. On a subset $V\subseteq T$, the point $g(w)$ is fixed by $\theta$ and has matrix $\exp(c\,i(w))$.

Use a system of rational twisted class representatives for a relation $N$. At the index $\gamma$, assume that whenever a matching point has separable norm polynomial, the entire matching fiber is given by that polynomial. This is the criterion of `SignedNormChartStatement` for a compatible signed source. Here the norm of $y$ is $y\theta(y)$.

Suppose $v\in V$, $g(v)$ matches, and $i(v)$ has separable characteristic polynomial. Take representatives $z_j\in V$ of the distinct $H$-orbits covering exactly the inverse image under $i$ of the matrix conjugacy class of $i(v)$. Then

* The norm polynomial of every representative at $\gamma$ equals the separable characteristic polynomial of $g(v)^2$.
* For $w\in V$, the point $g(w)$ matches exactly when $w$ lies in one of the indicated $H$-orbits.
* There is an injection from the Lie indices to the rational class indices, with a twisted transporter from each selected representative to $g(z_j)$. A representative is twisted conjugate to $g(w)$ for $w\in V$ precisely when its index is the image of some $j$ with $w\in H z_j$.

In particular the image consists precisely of the rational classes meeting $g(V)$. The argument uses [recovery of transporters and characteristic polynomials from squares](SignedNormFiber.md). At a square dilation, $V$ can be the preimage of the chart under multiplication by the square of the dilation parameter. The statement does not require every class to meet the chart.
