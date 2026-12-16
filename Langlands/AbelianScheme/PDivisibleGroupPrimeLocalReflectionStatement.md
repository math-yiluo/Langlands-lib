# Reflection of prime-local integrality by the p-divisible group

Let $A$ and $B$ be abelian schemes over a perfect field $k$ of characteristic
$p$. Suppose a rational homomorphism $f$ from $A$ to $B$ acts on the rational
$p$-divisible groups as the image of an integral tower map $h$. Then
`PDivisibleGroupPrimeLocalReflectionStatement` says that $f$ comes from
$\mathbb Z_{(p)}\otimes_{\mathbb Z}\operatorname{Hom}(A,B)$ under
`homPToHom0`. In particular the premise concerns the action of a given
rational abelian homomorphism. There is no claim that every integral tower
map arises from an abelian homomorphism.

This is the converse integrality criterion to
`rationalPDivisibleGroupFunctor_map_primeToPRationalization`. It combines
the denominator argument of `Tate.PrimeAdic.exists_primeToP_integral_multiple`
with the scheme kernel test used in `HomTowerInjectivity`. The full tower
retains the kernel of multiplication by each power of $p$, even in
characteristic $p$ where testing on geometric torsion points can lose
information.
