# Hecke systems at a set containing a finite place

In *A stable trace formula III. Proof of the main theorems*, §9, pp. 129–131,
Arthur evaluates the translated sums at $V=S$ and reads off the unipotent
coefficients. `HeckeSystem` fixes the data for this step. It uses the Hecke
space of `GeometricTests.hecke` at a finite set $S$ containing the infinite
places, the central character trivial on the bounded factors outside $S$,
the rational centre and its Jordan action, and the distribution basis and
coefficient families at $S$. For a quasi-split group it includes regular
orbital normalizations and a compatible stable basis. `toCase` retains the
group, the central data, the tests, the distributions and the coefficients.

`comparison` assumes the recursion and coefficient range statements, the
vanishing statement of §9, `HeckeCoefficientComparisonStatement`, and the
trace, induction and descent inputs of `AdmissibleTraceData`. It requires
one finite place $q\in S$. The lemmas in `EqualLevelVanishing` give (9.3)
and (9.4) on admissible tests, with the latter restricted to stably null
tests of a quasi-split group. The cited Hecke comparison applies the
localization at $q$ to these sums and gives both unipotent conclusions.
The same result then uses the noncentral and central descent inputs of
STF II to obtain `EllipticComparison` for admissible elements. This use of
localization requires no second finite place.

For the return to a smaller set, `Enlargement.HasHeckeTrace` says that the
entire enlarged coefficient case is the case of a Hecke system with those
trace data. `ReturnRange.HasHeckeTraces` requires such data for the enlarged
full group and each enlarged proper Levi at every level in the range.
`enlargedComparison` applies the preceding result separately to each, using
the same $q$. This proves the `EnlargedComparison` input of the return
argument, without assuming the unipotent conclusions on those groups.
