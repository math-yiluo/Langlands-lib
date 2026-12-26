# Pairs of tests for central projection

In Arthur, *A stable trace formula II*, §2, pp. 23–24, a translated test
and a projected test give corresponding tests on the proper auxiliary
groups. `PeriodTransfers` describes a family of such pairs closed under
matching. The first entry is a family indexed by \(Z_S^1\). Scalar
factors such as \(\widetilde\eta'(z)\) in the transfer of a translation
are included in this entry on the auxiliary group. The second entry is a
single test. Each pair uses the same group and set of places, possibly
with different central data.

The structure requires admissibility, Weyl constancy, the transfer
conditions on both systems of bases, a weight-preserving correspondence
of proper representatives and compatible pairs of matching tests.
Each child has to meet the dimension or quasi-split inner form criterion
of II, p. 15, relative to the original group. These are hypotheses.
In particular the structure alone does not specify the projection of an
ambient test or prove that it commutes with transfer.

`allowed_of_eval` uses localization to intersect the support of an
admissible test with a semisimple locus. Weyl constancy then proves
admissibility of the locus. `stable_expansion` starts with the expansion
on the entire extended elliptic domain from *A stable trace formula I*,
§7, Lemma 7.2. A nonzero summand occurs on an admissible index. The
support assertion there forces it to be stable. Reindexing gives the
stable sum with zero extension outside admissibility.

`lower_residual` applies this calculation to the actual auxiliary family
selected by the coefficient solution. It obtains the support assertion
from `InductionHypothesis` using the case membership and the specified
induction step. This justifies replacing the stable restriction by the
full residual on the smaller group.
