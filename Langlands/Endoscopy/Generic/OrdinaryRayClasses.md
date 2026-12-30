# Rational classes along a stable exponential ray

`OrdinaryRayClassesStatement` concerns an affine connected reductive group
$G$ locally of finite type over a nonarchimedean local field $F$ of
characteristic zero. Fix a local chart $e$ around zero satisfying the
[Lie exponential condition](../Tempered/GeometricChartStatement.md), a Lie
point $x$ and a finite transversal $(z_j)$ for the rational orbits in its
geometric orbit over a separable closure.

Let $t_l\in F^\times$ tend to zero. The ordinary transfer datum has a
system of representatives for a predicate $N$ under rational conjugacy.
Assume that eventually $N(c_l,-)$ picks out exactly the rational points of
the geometric conjugacy class of $e(t_l^2 x)$.

Then $e$ satisfies [the transporter equivalence](OrdinaryRows.md). For
all sufficiently large $l$, there is a bijection from the indices $j$ to
the group representatives at $c_l$. The representative $y$ paired with
$j$ is rationally conjugate to $e(t_l^2 z_j)$ and satisfies
$$D_G(y)^{1/2}=|t_l|_F^{d_j}D_{\mathfrak g}(z_j)^{1/2},$$
where the factors are the square roots of the absolute discriminants,
$d_j$ is the dimension of the Lie algebra modulo $\ker(\mathrm{ad}(z_j))$,
and the equality is taken in $\mathbb C$. The comparison combines
[stable exponentiation](../Tempered/StableExponentialStatement.md),
[the discriminant on the geometric class](../Tempered/StableDiscriminantStatement.md)
and [square dilation](../Tempered/OrdinaryDilationStatement.md).
It imposes no choice of Haar measures on centralizers.
