# Centralizers of invertible endomorphisms with semisimple power

Let $x$ be an invertible endomorphism of an $F$-space of dimension at most $r$. Assume $x^n$ is semisimple, $F$ contains a primitive $n$th root of unity $ζ$, $n$ is nonzero in $F$, and `KPMezoAssumptionOne n r c` holds. Then `kpPowerCentralizer` gives pairwise orthogonal idempotents $e_i$ indexed by $0\le i<n$, summing to one and commuting with $x$, such that

$$
C(x)=C(x^n)\cap\bigcap_i C(e_i)
$$

in the endomorphism algebra. Some $e_i$ may be zero. Thus the centralizer of $x$ is obtained inside that of its power by imposing preservation of the corresponding blocks.

## Proof

Take a polynomial root $z$ of $x^n$ from `kpPolynomialRoots_nonempty`. It is invertible and commutes with every endomorphism commuting with $x^n$. Put $t=xz^{-1}$. Then $t^n=1$, and inside the centralizer of $x^n$ commuting with $x$ is equivalent to commuting with $t$.

The formula `kpCyclicProjector` is the cyclic Fourier average $e_i=n^{-1}\sum_{k=0}^{n-1}(ζ^it)^k$. The sum over $i$ is one by the geometric series identity. The same identity gives $t e_i=ζ^{-i}e_i$. As each projector is a polynomial in $t$, multiplication of two projectors with distinct indices gives zero by the distinct eigenvalues. Idempotence follows by multiplying the sum by each projector. The expansion $t=\sum_i ζ^{-i}e_i$ proves the converse commutation implication in `kpCyclicProjector_spec`.
