# The stable discrete distribution by subtraction

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.5.8, pp. 1216–1217, starts with the stable discrete distributions
on the smaller endoscopic groups. For a quasi-split group with inner twist
and trivial character, take `A : D.Stability` and a family `B` satisfying
`B.Exhausts true`. For the invariant discrete distribution `disc`,
`B.stableDiscrete A disc` is

\[
 f\longmapsto I_{\rm disc}^{\tilde G}(f)-\sum_{G'\ne G}
 i(\tilde G,G')\,\mathrm{transfert}(\pi^{G'}_{\rm disc,st})(f).
\]

The transfer on tests is `TransferTests.transfer` of X.5.7. The sum here
is over all representatives, allowing the test to dictate its level.
`distribution` uses the complex unordered sum. Its reduction to a finite
sum at an admissible level needs the support and transfer hypotheses below.
`stableCoefficients` makes the analogous subtraction on a common normalized
spectrum, with the discrete coefficients `d` as input. The trace formula
identification of `disc` with the trace of `d` is a separate hypothesis.

## Indexing and weights

`AdelicEndoscopicFamily` uses `GlobalEndoscopicDatum` with the prescribed
local cocycle classes. Equivalence uses one conjugating element globally.
`globalData` supplies ellipticity and the dual centres used to compute
`Coefficient.mwCoefficient` as in VI.5.1. Relevance and unramifiedness are
input predicates for the given twisted space. For places outside `ram`,
`r j` records precisely where the latter predicate fails. At every level
$V\supseteq V_{\rm ram}$, `E V` lists exactly the representatives with
$r_j\subseteq V$. Finiteness is required at each such level.

`Exhausts true` restricts to proper data by excluding the full dual group,
which corresponds to the identity class in the quasi-split inner setting.
`Exhausts false` includes all relevant elliptic classes for X.5.9. The
family supplies the group and transfer realizations for each representative.
The construction is parametric in that assignment. It does not reconstruct
the group or matching rows from the matrix datum.

## Induction and projection

`DiscreteSource` supplies the auxiliary group, its stable combination and
its geometric and spectral transfer data. `DiscreteSource.Inputs` expresses
stability and semi-finiteness on that group, the controls and coherence of
X.5.7, an admissible matching level, and the comparison on individual source
pairs. `transferredPart` sums the transfer coefficients exactly over pairs
related by restriction of infinitesimal characters and spherical transfer.
`atPair` weights these sums by the same global coefficients.

The inputs from endoscopy include the realization of these data, the local
comparisons and vanishing at omitted ramified places. Across the family,
`AdelicEndoscopicFamily.Inputs` requires that a constituent with nonzero
transferred coefficient and outside fixed vectors can only come from a
datum unramified there. It also requires a common bound on the real parts
of the parameters visible at fixed infinite types. The separate bounds for
each datum alone would not give this uniform estimate. These definitions
make no assertion of stability of the difference.
