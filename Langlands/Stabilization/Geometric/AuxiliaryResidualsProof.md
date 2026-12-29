# Proof of identification of the auxiliary residuals

`auxiliaryResiduals` proves
[`AuxiliaryResidualsStatement`](AuxiliaryResiduals.md). It isolates the
use of stability on the smaller groups in Arthur, *A stable trace
formula I. General expansions*, §7, (7.5)–(7.6) and the proof of
Lemma 7.2, pp. 95–97.

Fix a solution of an ordinary family satisfying `OrdinaryFamily.Inputs`.
In the orbital range take all tests and assume that the solution admits
a coherent family of levels. In the elliptic range take admissible tests
at a selected large set of places containing a finite place. Each
immediate auxiliary setting has the same set of places, so the range
condition passes to it.

## Restricting the indices

Suppose an extended basis vector evaluates nontrivially on a test in the
specified range. Its part is allowed. In the orbital case this holds by
definition. For the elliptic range, localization forces the support of
the test to meet the locus of that part. Weyl constancy gives the same
polynomial tuple at every point of the locus as at a point of intersection.
Thus admissibility of the support implies admissibility of the part.

For the given solution, [`ordinaryLevels`](OrdinaryLevelsProof.md) gives
the conclusions of [`ordinaryRecursion`](OrdinaryRecursionProof.md) and
the conclusions for any supplied levels. Apply the orbital criterion
from the levels or the elliptic criterion from the recursion to each
auxiliary group. Suppose the smaller residuals are stable (`StableBelow`).
Every nonzero residual summand on a test in range has a nonzero
coefficient, so its index belongs to the extended set by `Covers`.
Its evaluation is also nonzero, so its part is allowed. The stability
criterion `OffStableZero` now forces the index to be stable. Thus
multiplying each summand by the indicator of the extended set gives
the same result as using the indicator of the stable basis, even if the
sets differ. This rewrites the expansion as a sum over the stable subtype.

The solution property identifies each orbital coefficient there with
the lower input. For the elliptic coefficients it does so after zero
extension outside admissibility. Whenever the evaluation is nonzero,
`localization` identifies admissibility of the whole part with that of
the index, so the zero extension leaves the evaluated term unchanged.
This proves `IdentifiesBelow`, the equality of `lowerForm` and
`auxiliaryResidual` on each smaller test space in range.

Conversely, take a stably null test in that range on any one auxiliary
group. The support conclusions of the recursion give discreteness of
the lower coefficients and bounded preimages. Hence
[`properExpansion`](ProperExpansionProof.md) makes `lowerForm` vanish
on this test. Identification then gives
vanishing of the full smaller residual, which is the required stability.
The converse uses each individual equality before summing over groups.

## Matched tests

Assume `StableBelow`. The transfer conclusion of the recursion supplies
matching tests for each auxiliary group, with admissible matching in
the elliptic case.
Choose them simultaneously. For **every** such family $(g_e)_e$ matching
$f$, apply the matched identity of
[`geometricExpansion`](GeometricExpansionProof.md) and substitute the
proved identification in each proper summand. Writing $R_{e,k}$ for
the full auxiliary residual in range $k$ and $R_{G,k}$ for the current
residual when $G$ is quasi-split gives
\[
 I^{G,\mathcal E}_k(f)
 = \sum_e \iota(G,G'_e)\,R_{e,k}(g_e)
 + \begin{cases}
      R_{G,k}(f) & \text{if } G \text{ is quasi-split},\\
      0 & \text{otherwise}.
   \end{cases}
\]
Taking $k=\mathrm{ell}$ gives (7.5) and $k=\mathrm{orb}$ gives (7.6).
The value is independent of the matching representatives. The proof
uses no stability assumption on the current residual.
