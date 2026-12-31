# Rational stabilizers on the exponential graph

`ExponentialStabilizerStatement` concerns an affine group scheme $G$
locally of finite type over a characteristic-zero nonarchimedean local
field $F$. Suppose $(x,g)$ lies on the series graph
[`IsLieExponential`](../Weighted/LocalExponential.md). Thus for every
matrix representation $\rho$ the series
$$
\sum_{m\ge 0} \frac{d\rho(x)^m}{m!}
$$
converges to $\rho(g)$.

Then $(nx,g^n)$ lies on the graph for every positive integer $n$,
and $x$ is the unique Lie vector paired with $g$. In particular for
the identity twist the **full** rational centralizer of $g$ equals
the stabilizer of $x$ under the adjoint action. The group convention
tests $v^{-1}gv=g$, which picks out the same subgroup as
$\operatorname{Ad}(v)x=x$.

This is an internal consequence of the matrix series and local
exponential charts. The subgroup equality lets one compare stabilizer
Haar measures in the group and Lie orbital integrals. It uses neither
regularity nor a prescribed chart radius for $x$. The statement only
applies to pairs on the graph and makes no assertion of convergence
at arbitrary Lie vectors.
