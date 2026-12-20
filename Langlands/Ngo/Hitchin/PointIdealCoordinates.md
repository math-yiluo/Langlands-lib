# The degree coordinates of moving point ideals

Fix a scheme $Y$ over a field $k$, an open $U\subseteq Y$ and a morphism
$i:X\to Y$ for which the composite to $\operatorname{Spec} k$ is proper,
with $X$ integral of dimension at most one. `PointGenerator` consists of a
Picard class $b$ on $Y$ with three properties.

* The degree of $i^*b$ is $-1$.
* The pullback of $b$ along any morphism whose image misses $U\cap i(X)$
  is trivial.
* Every closed point of $Y$ in $U\cap i(X)$ has invertible ideal, and the
  image of its ideal class in `lineComponents Y` equals that of $b$.

`chartClass` constructs this data when $k$ is algebraically closed, $Y$ is
proper, $X$ is smooth of relative dimension one over $k$, and the map
$i^{-1}U\to U$ is an open immersion with nonempty source.

The open $V=i^{-1}U$ is irreducible. Choose a closed point there, which
exists by the Jacobson property and gives a $k$-point $s$. Take $b$ to be
the ideal class of its image in $Y$, using `pointInvertible` for the open
immersion $V\to Y$. Since $V\to U$ is a monomorphism, the pullback of the
point of $U$ along it is $s$. Pasting with the restriction square identifies
the pullback of the point of $Y$ along $i$. Its ideal on $X$ is invertible
and has degree $-1$ by `Scheme.Hom.isInvertible_ker_fieldPoints` and
`Scheme.degree_toModules_ker_fieldPoints` in
`WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch`. Away from the image
the pulled back ideal has empty support and hence is the unit ideal.
`idealClass_pullback` converts both ideal computations to Picard classes.

For the third property, a closed point in the open image gives a $k$-point
of $Y$ lifting to $V$. Its kernel is the vanishing ideal of the singleton
since the source is reduced. Apply `pointClass_eq` from `MovingPointIdeal`
to this lift and $s$ on the connected scheme $V$.
