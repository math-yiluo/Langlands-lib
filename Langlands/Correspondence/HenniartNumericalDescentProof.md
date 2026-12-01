# Conditional descent for Henniart's numerical correspondence

`Langlands.Henniart.numericalDescent` proves
`NumericalDescentStatement.{uK, uW, uV}` for independent field, Weil
representation, and supercuspidal representation universes. From (I1),
(LD), (I4), the twist Swan bound, and Artin conductor existence it gives
equal refined counts with finite supercuspidal strata at every slope and
rank bound, surjectivity of every numerical injection, and finite equal
orbit counts by exact conductor. [Statement](HenniartNumericalDescentStatement.md)

The proof inducts on the rank bound \(N\) with the field and the slope
cutoff universally quantified. The bound zero is vacuous. Given the
counts up to \(N\), `exists_supercuspidalConductor` supplies a finite
conductor \(a\) for each supercuspidal class of rank \(n\le N\).
Its Swan exponent is \(s=a-n\) by natural-number subtraction. The
cutoff \(x=s\) satisfies \(s\le nx\), so the forward counting
implication of `refinedStrata` puts the class in the image of any
numerical injection. This supplies the lower-rank premise of (I4) at
bound \(N+1\). [Finite conductors](HenniartNumericalConductorStrata.md)
[Counting implication](HenniartRefinedStrataProof.md)

At bound \(N+1\), negative cutoffs are vacuous because Swan exponents
are nonnegative and ranks are positive. For a nonnegative cutoff,
`cyclicTower` supplies a `ReachesCloseRange` witness, which the proof
uses for induction on the tower. At the final step, (I4) supplies
injections over the top field and `numericalBaseCase` gives the
counts there using (I1) and (LD). The proof applies `descentStep`
with that step's compatible injections, the twist Swan bound, and
Artin conductor existence. At an earlier step, the counts over the
top field come from the tower induction hypothesis. The counts
depend only on the field, slope, and rank bound, so each step can
use its own compatible pair. [Cyclic tower](HenniartCyclicTowerProof.md)
[Base case](HenniartNumericalBaseCaseProof.md)
[One-step descent](HenniartDescentStepProof.md)

The same counting implication at bound \(n\) gives surjectivity
in rank \(n\). The first step of a tower at slope zero supplies
a rank-\(n\) injection via (I4), whose lower-rank premise now follows
from surjectivity in all ranks. `conductorOrbitEquiv` uses this
bijective injection and Artin conductor existence to match the
unramified-twist orbit strata at each exact conductor. The
equivalence preserves cardinality and transports finiteness from
`supercuspidalOrbitStratumFiniteness` to the Weil stratum. Exact
conductors keep the rank-one strata at conductors zero and one
distinct even though both have Swan exponent zero.
[Conductor strata](HenniartNumericalConductorStrata.md)
[Supercuspidal finiteness](HenniartOrbitStratumFinitenessProof.md)

The descent follows §6.6, Theorem `thm:descent`, and Remark
`rem:compareH88`(5) of *The numerical local Langlands correspondence
for GL_n: counts on the two sides and the recommended route of proof*,
registered as `operator-numerical-llc-route-2026-11-16`,
`numerical-LLC-route.tex`, lines 1211–1233, SHA-256
`b57ba9428a0d664d0c6beed75bbc2a2d0d73638718a8080c2f913b75acbbb3c8`.
The outer rank induction supplies the lower-rank hypothesis of the
published (I4). The comparison of exact-conductor strata uses the
resulting surjectivity and the conductor preservation of the
injections.
