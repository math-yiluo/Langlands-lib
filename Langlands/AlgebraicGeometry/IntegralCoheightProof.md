# Coheight under an integral morphism

`Langlands.AlgebraicGeometry.integralCoheight` proves `IntegralCoheightStatement`
from `Langlands.AlgebraicGeometry.IncidenceProjection`. For an integral morphism
$g\colon X\to Y$ and any point $x\in X$, it gives
$$
\operatorname{coht}(x)\leq\operatorname{coht}(g(x)).
$$

The key step is `strictMono_of_isIntegralHom`. Suppose $a<b$ in the scheme
order, so $b$ is a strict generalization of $a$. Choose an affine open $U$
around $g(a)$. Its inverse image $V$ is affine by integrality and contains
$b$ because it is an open neighborhood of $a$.

On an affine open, `primeIdealOf_lt_iff` identifies the scheme order with
the reverse of prime inclusion. Indeed the inclusion of the open and its
isomorphism with the spectrum of its sections both preserve and reflect
specialization. Thus the primes of $b$ and $a$ in $\Gamma(X,V)$ satisfy
$\mathfrak p_b\subsetneq\mathfrak p_a$. By `Ideal.IsIntegral.under_lt_under`,
contraction along the integral map $\Gamma(Y,U)\to\Gamma(X,V)$ preserves
this strict inclusion. `IsAffineOpen.comap_primeIdealOf_appLE` identifies
the contracted primes with those of $g(b)$ and $g(a)$, giving $g(a)<g(b)$.

Every chain of strict generalizations from $x$ therefore maps to a chain
of the same length from $g(x)$. `Order.coheight_le_coheight_apply_of_strictMono`
compares the suprema of these lengths, including the case of infinite coheight.
