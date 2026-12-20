# Detecting upper weight bounds by finite direct image

Let $k$ be a finite field and $\ell$ a prime invertible in $k$. Fix an
embedding $\iota:\overline{\mathbf Q}_\ell\to\mathbf C$. Let $f:X\to Y$
be a $k$-morphism with $X$ locally of finite type and $Y$ quasi-separated
of finite type over $k$.

`FiniteWeightDetectionStatement` first asserts that $f^*$ takes bounded
constructible Weil complexes mixed of weights at most $w$ to complexes
with the same upper bound. Here $w$ is real and the bound in ordinary
cohomological degree $b$ is $w+b$, using filtrations as in `WeilMixed`.

Suppose in addition that $f$ is finite. Then the counit $f^*f_*G\to G$
is epic for every Weil sheaf $G$ on $X$. For every bounded constructible
Weil complex $K$ on $X$ and every $w$, the upper bound $w$ holds for
$Rf_*K$ if and only if it holds for $K$. In particular, $Rf_*K$ is mixed
if and only if $K$ is mixed.

The last implication from direct image to source is used for the finite
part of a localization triangle in Deligne, *La conjecture de Weil. II*,
Publ. Math. IHÉS 52 (1980), §6.1.8, pp. 244–245, after triangle (2).
The fixed-bound formulation here is a derived result for Weil complexes
relative to one embedding. It uses exact finite direct image and the local
Frobenius polynomial formula of `DeligneLaumon.Reduction.QuasiFiniteStalk`.
