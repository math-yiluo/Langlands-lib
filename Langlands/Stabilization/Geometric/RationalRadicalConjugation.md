# Rational conjugation on a normal image

`RationalRadicalConjugationStatement` concerns a homomorphism
$j:U\to P$ of affine group schemes over a field $k$, with $U$ locally
of finite type. Assume the pointwise range of $j$ is normal on every
test scheme. Fix an algebraically closed Galois extension $K/k$ and
$t\in P(k)$. Suppose that the only $v\in U(K)$ for which $j_K(v)$
commutes with $t_K$ is the identity. Then for every $u\in U(k)$ there
exists a unique $v\in U(k)$ satisfying
$$
 j(v)t j(v)^{-1}=t j(u).
$$
Here the extension uses `GaloisPointComparison.rationalExtend`. The
normality assumption uses the range functor, so no surjectivity assertion
on the points of a scheme-theoretic image is implicit.

This is a rational form of the commutator argument in
`GroupScheme.Dynamic.UnipotentConjugation`. It uses the affine
Ax–Grothendieck theorem over $K$ and descent of a unique point. The
intended application to ordinary orbital induction in Arthur, *A stable
trace formula. I. General expansions*, §1, p. 22, (1.7), takes $P$ to be
a parabolic and $U$ its unipotent radical. Right multiplication here
agrees with the radical translate in `LeviInduction.Integration.OrbitMatch`.
Establishing the geometric stabilizer hypothesis for a given Levi element
and passing to products of local height domains require further arguments.
