# A common denominator for the completed rank-one normalization

Write $R$ for `regularizeSimplePoles Λ`, the meromorphic normal form of
$s(s-1)\Lambda(s)$. Define `rankOneEntireDenominator` by
$$G(z)=R(z+1)E(z).$$
Assume the completed function $\Lambda$ has `HasSimplePoleProfile` for some
pole condition, is bounded on vertical strips away from zero and one, and
$\Lambda(2)\ne0$. Let $E$ be an entire unit of exponential growth on every
vertical strip. Then `rankOneEntireDenominator_spec` proves that $G$ is
entire, nonzero at one and of exponential growth on all strips. Indeed,
`regularizeSimplePoles_spec` gives the analytic assertion. At large height
the shift preserves imaginary parts and multiplication by the two linear
factors preserves exponential growth.

Suppose $N$ represents $M$ divided by `rankOneNormalizingScalar Λ E` off a
discrete set. The raw scalar is $\Lambda(z)/(\Lambda(z+1)E(z))$. The
identity `rankOneEntireDenominator_mul` reads
$$G(z)M(z)=(z+1)z\Lambda(z)N(z)$$
in every punctured germ. Nonvanishing at two excludes an identically zero
meromorphic germ anywhere by connectedness. Thus the proof can cancel
$\Lambda(z)$ and $\Lambda(z+1)$ in punctured neighborhoods. Normal forms
and the raw expressions agree there after shrinking the neighborhoods.

If $N$ has exponential growth on right strips,
`hasRightQuotientGrowth_of_rankOne` now supplies `HasRightQuotientGrowth M`.
The numerator is a product of the two linear factors, the completed function
and $N$. The argument uses the stipulated growth of $E$ and $N$ and makes
no assumption on a uniform lower bound for $|\Lambda(z+1)|$.
