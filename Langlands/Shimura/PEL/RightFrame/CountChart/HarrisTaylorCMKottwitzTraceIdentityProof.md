# The virtual Frobenius polynomial on the CM tower

`cmHarrisKottwitzTraceIdentity` proves the count version of Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. **108** (1992), §5, (5.5)–(5.6), p. 663, under the detailed
[tower, coefficient and local hypotheses](HarrisTaylorCMKottwitzRegularStatement.md).
In particular, assume the division condition and either `3 ≤ n` or a second
real place. The algebraic coefficient system and the admissible finite part
are absolutely irreducible over the number field `K`.

Apply `cmHarrisKottwitzTraceIdentity_of_powerTrace` to
`cmHarrisKottwitzPowerTraceIdentity` at the given level with the same two
derived-category universes. The [power traces](HarrisTaylorCMKottwitzPowerTraceStatements.md)
give the analogue of (5.5). The [reduction](HarrisTaylorCMKottwitzRegularReduction.md)
uses `cmHarrisKottwitzGoodReductionUnramified` at the auxiliary and chart
places and `cmHarrisKottwitzCohomologyDegreeBound` above degree `2(n−1)`.
Then `cmHarrisKottwitz_traceIdentity_atPlace` gives (5.6) from eventual
power sums for invertible Frobenius operators. This retains the signed
integer, including zero, and enlarges the exceptional set to exclude bad
reduction. The local frame polynomial uses `θ.comp (starRingEnd ℂ)` and
geometric Frobenius acts at `vθ`. The nonspherical case gives virtual
characteristic rational function `1`. Regular highest weight is unnecessary here.
