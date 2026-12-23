# Testing variation at prime orders

For regular inversion as in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.4.9, pp. 91–92, one can restrict
the [pointwise test](OrbitSeparation.md) to certain prime orders. Work
over a nonarchimedean local field of characteristic zero. Let $n$ be
such that the $n$th power of the twist is geometrically inner. A positive
such $n$ gives a finite list of primes.

Fix a regular base point $p$, its full twisted centralizer $Z$ and an
enclosing torus $T$. `primePoints` is the set of strongly regular $q$
outside the rational twisted conjugacy class of $p$ obtained by a torus
conjugator $t$ such that $t^\ell\in Z(\bar F)T(F)$ for some prime
$\ell\mid n$. `PrimeSeparation` asks for each of these points that a
character shift available from every row of the chosen set change the
relative transfer factor there.

`kernelSeparation_iff_prime` identifies this test with separation of the
nonidentity classes in $\ker(H^1(F,Z)\to H^1(F,T))$. The forward
implication restricts the pointwise test on the full torus orbit. For the
converse, first take a nonidentity kernel class $y$ killed by a prime
$\ell\mid n$. It has a rational representative in the torus orbit. This
representative is regular because it matches a row through $p$, and the
[power criterion](TorusPowers.md) puts it among the test points. The change
in the relative value detects $y$. For an arbitrary nonidentity kernel
class $a$, its order $d$ is finite and divides $n$ by the
[norm calculation](TorusNorm.md). Choose a prime $\ell\mid d$. A character
nontrivial on $a^{d/\ell}$ is nontrivial on $a$.

`fullVariation_iff_prime` combines this argument with shifts from fixed
dual torus points. `characters_of_prime` supplies the character rows
when both types of shifts are available at every essential point. For a
geometrically inner twist the kernel is trivial, so `fullVariation_iff_inner`
and `characters_of_inner` require only the fixed dual torus shifts. These
are conditional criteria on a local family.
