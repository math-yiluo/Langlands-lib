# Products and quotients in the completed normalization

`rightQuotientGrowthAlgebra` consists of functions $f$ for which $Df=N$ away from a discrete set. Here $D$ is entire, nonzero somewhere, and of exponential growth on every vertical strip. The numerator $N$ has exponential growth on strips $0\leq\Re z\leq b$. This growth condition alone imposes no meromorphy on $f$.

The algebra structure uses `HasRightQuotientGrowth.add` for sums. For products one multiplies denominators and numerators separately. The identity theorem implies that both denominators are nonzero on a common punctured neighborhood of zero. The same argument allows division by any nonzero entire function of strip exponential growth by absorbing it into the denominator. The division lemma also covers the identically zero divisor by Lean's zero convention. Recovering a bound on $f$ from one on $Df$ requires $D$ nonzero somewhere.

`hasRightQuotientGrowth_of_normalized_quotient` applies this cancellation to `rankOneEntireDenominator_mul`. With the hypotheses on $\Lambda$ and $E$ of `rankOneEntireDenominator_spec`, the cleared operator value equals
$$
 (z+1)z\Lambda(z)\,\frac{M(z)}{r(z)}
$$
off a discrete set, where $r$ is `rankOneNormalizingScalar`. The polynomial and $\Lambda$ satisfy the strip bound directly. Thus a quotient estimate on the normalized operator suffices, even if it uses additional entire denominators. `hasRightQuotientGrowth_of_completedPair_quotient` specializes the result using nonvanishing at two for a completed pair and the strip estimate for `completedPairEpsilonProduct`. It assumes the simple pole profile, boundedness in vertical strips and the quotient bound for the normalized operator.
