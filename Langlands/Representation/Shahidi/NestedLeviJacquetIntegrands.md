# Jacquet integrands for the two bracketings of three blocks

`leftNestedJacquetIntegrand` and `rightNestedJacquetIntegrand` evaluate the
outer section on its two-block open cell, evaluate the inner section in the
appropriate tensor factor on its own open cell, and apply both Jacquet
kernels. The outer rectangle comes first in both definitions.

For each fixed outer coordinate, `leftNestedJacquetIntegrand_stabilizes`
and `rightNestedJacquetIntegrand_stabilizes` apply the relevant tensor
contraction to the outer coefficient and use the given stabilized inner
functional. The resulting inner value is exactly the outer Jacquet
integrand whose inducing form is that stabilized inner functional.
This calculation applies the open-cell formula of Shahidi, *Fourier
transforms of intertwining operators and Plancherel measures for GL(n)*,
Amer. J. Math. 106 (1984), p. 72, (0.2), to each successive induction.
