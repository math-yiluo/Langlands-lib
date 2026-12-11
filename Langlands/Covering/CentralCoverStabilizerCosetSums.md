# Covering stabilizer coset sums

`coverStabilizerCosetSum` sums the translates of a twisted inducing section over
\((V(F)\cap wP(F)w^{-1})\backslash V(F)\). Here \(V\) is the target radical, and
the rational representative \(w\) and the adelic radical act through their lifts.
Right multiplication by a rational radical point reindexes the sum. The map
sending a representative \(v\) to the \(P(F)\)-coset of \(w^{-1}v\) is injective,
so a summable Eisenstein majorant with a continuous external weight gives
local uniform convergence and continuity of the sum.

`coverStabilizerIntegral_eq_constantTerm_cosetSum` unfolds the normalized
constant term of this sum into the stabilizer integral. Translates of a
fundamental domain for \(V(F)\) form a fundamental domain for the rational
stabilizer. Both quotient measures come from the same normalized Haar
measure on \(V(\mathbb A)\). Absolute integrability on the stabilizer quotient
allows integration of the orbit sum over the smaller domain. The argument
uses only the restriction of the covering section to a lifted radical orbit.

The rational stabilizer and its adelic integral occur in Bernstein and Lapid,
*On the meromorphic continuation of Eisenstein series*, §6.10, equation (6.17).
[Journal article](https://doi.org/10.1090/jams/1020)
