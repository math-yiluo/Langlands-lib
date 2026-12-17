# A common level for two finite adelic frame problems

For a rational order $\Lambda$ in $B$, `adelicFrameOrder Λ M` is the
additive subgroup $I=M\widehat\Lambda$ of the finite adelic algebra.
At nonzero $M$, `adelicFrameOrder_eq` identifies it with the closure of
the scaled rational order. For a stable full order it is compact and open.
The proof uses the integral coordinates of an order basis for compactness
and `isOpen_finiteAdelicClosure_scaledLattice` for openness. The same
coordinates show stability under multiplication by integral finite adeles.
Continuity extends stability under the involution from the rational order.

Let $B$ be finite dimensional and simple with involution $\sigma$ of the
second kind. Let $a$ be a symmetric rational unit with finite adelic
image $u$. `exists_adelicFrameComparison` gives a positive integer $L$
such that `HasAdelicFrameComparison σ u I` holds for every positive
multiple $M$ of $L$. This predicate requires `IsFrameOrderLevel` for both
$u$ and $1$, an `IsComplementFrameTwist` between them and a common
filtration on the projected summand satisfying `IsFrameFiltrationAt`
for both. The half scalar is the image of $1/2$.

The construction takes $S$ and a factor from `exists_integralFrameFactor`,
$N$ the product of the primes in $S$, and a positive denominator $d$
for $a^{-1}$ in $\Lambda$ by `exists_nsmul_mem_order`. Take $L=2Nd$.
The inverse coefficient then has the required denominator in the finite
order by the diagonal inclusion. Apply `frameOrderLevel_of_dvd` to both
coefficients. The integral factor and its inverse preserve the scaled
order on the right, so `complementFrameTwist_scaledOrder` applies to the
complement of $e_S$. Finally `tendsto_framePlaceProjector_pow` and
`IsFrameOrderLevel.filtration` give the common filtration $e_S N^n I$.
