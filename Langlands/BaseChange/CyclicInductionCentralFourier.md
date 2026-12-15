# Finite Fourier inversion for central averages

`CyclicInductionCentralFourier` concerns a commutative Hausdorff topological
group $C$ with Haar measure $\mu$, a compact subgroup $K$, and an open
subgroup $U\le K$. There is a finite family of unitary characters $\chi_i$
of $C$ with open kernels and a nonzero constant $c$ such that
$$
 \sum_i \int_C \chi_i(z) f(z)\,d\mu(z) = c f(1)
$$
for every complex function supported in $K$ and invariant under $U$.

The proof `cyclicInductionCentralFourier` takes all characters of the finite
quotient $K/U$ and extends them from $K$ to $C$ by
`exists_circle_character_extension`. Each kernel contains $U$. Each
integrand is locally constant with compact support. By the finite character
orthogonality relation `AddChar.sum_apply_eq_ite`, their sum vanishes off
$U$ and equals $[K:U]f(1)$ on $U$. Thus $c=[K:U]\mu(U)$, which is nonzero
by openness and compactness.

`exists_centralOrbitalAverage_sum` applies this argument to the center of
$G=\mathrm{GL}_n(F)$ over a nonarchimedean local field, for $n>0$. Let $h$
be a Schwartz–Bruhat function supported in determinant degree zero. For all
regular elliptic $x$ of degree zero, the same finite sum of central orbital
averages of $h$ equals $c$ times its integral over $G/Z$ along
$q\mapsto qxq^{-1}$. In fact the orbital integral at $zx$ vanishes outside
the compact degree-zero central subgroup. The folding subgroup from
`CentralCharacterOrbitalDensity` fixes $h$ by translation, and
`centralOrbitalAverage_eq_integral_center` puts the integrals in the order
needed for Fourier inversion.
