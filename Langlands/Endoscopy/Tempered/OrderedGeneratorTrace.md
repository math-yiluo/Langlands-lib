# Generator traces from an ordered parabolic

`InducedLabels.OrderedGeneratorData.tests` reduces the complementary-component
trace tests at a proper tempered presentation to ordered transfer on the
Levi, determinant covariance and data on the residual index. This internal
reduction uses the normalization in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§§1.6–1.7 and 1.10. The product calculation in the proof of Lemma 6.3.1
and the even orthogonal issue in Remark D.2.2 motivate the two comparisons.

`GeneratorPrinciples` collects the implications for connected fibers,
ordered images, lifting, [ordered tempered matching](OrderedTemperedMatchingStatement.md)
and [determinant covariance](DeterminantCovarianceStatement.md).
`OrderedGeneratorData` supplies an ordered parabolic for the given operators,
a reflection chart, and a character with the determinant formula both on
the group and after projection of the parabolic to the residual factor.
The same character is used for the integral at each good reflection.

Assume the table is presented and the split zero endpoint is trivial.
At the even orthogonal target one needs multiplicity one, a splitting and
the operator laws. For tempered keys on the strictly smaller residual index
one needs the pairing, ECR2 and multiplicity one. In the even orthogonal
case away from the split zero endpoint one also needs bijectivity of the
pairing and the determinant action.

The proof obtains connected fibers on that index and applies ordered
matching once. The resulting twists work simultaneously for each residual
generator paired with the trivial Weyl element and each good reflection
paired with zero. The endpoint clause bypasses these generator matches
when the residual group is split of dimension zero. Tempered descent to
the residual parameter gives its multiplicity one, and the residual group
has the kind of the target. Determinant covariance now gives transport.
The normalized unit and multiplicativity of the extension give the paired
unit. [Trace cancellation](GeneratorTrace.md) finishes the proof without
using a determinant action at the target.
