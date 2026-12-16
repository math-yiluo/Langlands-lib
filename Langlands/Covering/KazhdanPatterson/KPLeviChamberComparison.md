# The relative scalar sum for Levi chamber factors

Let $x$ be a Levi element over a field of characteristic zero containing a
primitive $n$th root of unity. Assume Mezo's Assumption 1 and primary blocks
(`KPPrimaryLevi`). Fix a block $i$ and represent the block scalars modulo the
diagonal by the tuples $b$ of $n$th roots of unity with $b_i=1$.

`KPLeviClass.chamberValue` forms the sum of `KPChamberSum` with coordinates
$z$ and factors indexed by ordered pairs of blocks. A factor can depend on
the ambient centralizer $Z$ of the semisimple part and the orbit of the
unipotent part under the Levi centralizer of the semisimple part. The factor
is set to one when the corresponding block vanishes on all of $Z$.

For all injective $z$ and all such choices of factors, `chamberValue_sum` gives

$$
\sum_b \operatorname{chamberValue}(bx)=\operatorname{chamberValue}(x^n).
$$

In fact `exists_chamber_translate` singles out one $a$ that works simultaneously
for all factors and coordinates. Choose it by `exists_aligned_jordan`. The
ambient semisimple centralizer for $ax$ coincides with that for $x^n$ by
polynomial recovery. Scalar translation preserves the unipotent part and its
Levi centralizer orbit. The orbit is also preserved by powering, by equality
of the Levi semisimple centralizers and `kpLeviUnipotent_pow_conjugate`.
For any other $b$, the centralizer for $bx$ commutes with the block scalar
$b/a$, since it centralizes both semisimple parts for $bx$ and $ax$. Thus its
nonzero blocks can only join equal values of $b/a$. The normalization at $i$
makes this partition nontrivial, so `chamberSum_zero_of_separation` applies.

`chamberValue_limits` allows both the factors and the coordinates to vary.
Given convergence at the power and eventual injectivity of the coordinates,
each translated value converges and the limits sum to the value at the power
in the limit. This follows from the same choice of $a$ throughout.

This is the algebraic comparison in Mezo, *Comparisons of general linear
groups and their metaplectic coverings II*, §3, Lemma 3.2, pp. 530–531.
The pair factors abstract the dependence of the products on p. 531.
The comparison leaves the construction and analytic convergence of Arthur's
specific factors open. See also Arthur, *The local behaviour of weighted
orbital integrals*, §5, (5.1), p. 244, and §8, Lemma 8.2, p. 263.
