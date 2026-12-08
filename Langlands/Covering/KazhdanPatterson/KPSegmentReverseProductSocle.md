# Socles of reverse products of preceding segments

Module `Langlands.Covering.KazhdanPatterson.KPSegmentReverseProductSocle`.

`KPPairJacquetHeadAvoidance` asks for a weak cuspidal class that occurs
in every Jacquet head of the second factor and is absent from every
weak cuspidal support of the first factor. A Jacquet head means a weak
cuspidal support of the first factor of a supplied tensor subquotient
of a two-block normalized Jacquet module. The condition also includes
every weak cuspidal support of the second factor itself.

The class prevents the second row of a support matrix from contributing
to the first column. The first row and column have the same total
degree, which forces the other off-diagonal entry to vanish. For
positive-rank irreducible factors, `KPJacquetInductionSupportCriterionFor`
then gives multiplicity one of the inducing tensor in the normalized
Jacquet module of its normalized induction. The socle result applies
this multiplicity calculation to a supplied normalized product at the
fixed compatible ambient character.

`KPCuspidalSegment.Precedes.memberWeakClass_ne_first` proves that the
first weak class of a preceding segment \(A\) is absent from the
later segment \(B\). The proof transports member classes to the
common cuspidal line in the precedence condition. Equality of
ranked supports identifies the initial weak classes, and uniqueness
of the reducibility exponent propagates this equality to equal
offsets on the two lines. On the common line, the first coordinate of
\(A\) is strictly before all coordinates of \(B\).

`IsKPPairProduct.exists_isIrreducibleSocle_of_reversed_precedes`
uses the support criterion and `KPReducibilityExponentUnique` for
the fixed family to apply this absence to a supplied product
\(Z(B)\times Z(A)\). It uses `KPSegmentHeadSupportFor` and the prefix
formula of Kaplan, Lapid and Zou, Proposition 7.2, p. 1082, to place
the first class of \(A\) in each Jacquet head of \(Z(A)\).
With `KPTensorFactorsFor`, every weak cuspidal support of \(Z(B)\)
consists of classes of members of \(B\).

The support matrix and multiplicity argument use Kaplan, Lapid and
Zou, §5.4 and §5.5, Proposition 5.7 and Lemma 5.8. The irreducible
socle in the reverse order is the constituent used by Lapid and
Mínguez in the proof of Appendix A, Lemma A.9.
[Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
