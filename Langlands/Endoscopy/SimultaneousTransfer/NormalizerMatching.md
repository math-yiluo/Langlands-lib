# Simultaneous change of the Levi source and the auxiliary chart

In the comparison of Levi matching conditions in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. I, I.4.12, (1) and
(2), p. 97, the source can be moved by the normalizer action of I.3.1,
p. 57. This is a derived criterion for identifying the individual rows
before taking invariants. The source character convention is that of
I.2.1, p. 28, for conjugation by the inverse element.

Let \(A,a\) be two local matchings with the same Levi source, \(n\) a
rational twisted normalizer element and \(U\) a change of stable charts.
`SourceLevi.RowChange` requires the following data.

* The source isomorphism by forward conjugation and the target change
  align the norm charts.
* On carried pairs, the new factor equals the old factor times the
  transition weight \(b\) and \(\omega(n)^{-1}\).
* On matching source rows for \(a\) singular in the ambient space, neutral
  Haar measures satisfy `RegularVolume`. Ambient coherence supplies this
  comparison on the common regular locus.

With characteristic zero, row laws and ambient coherence, `RowChange.identify`
gives `Matching.Identification` for the Weyl action of the class of \(n\)
and the descended change \(U\). It does not require the existence of
matching test functions.

`LocalMatching.support_eq_reps` identifies the finite support with the
chosen consistent transversal. Indeed each summand has a nonzero twist
root and a unit factor, and the component index is the cardinality of a
finite nonempty quotient. The projection of each new target row has a
preimage in the old target chart. Alignment transports geometric strong
regularity, so every lift to the old auxiliary group is regular, even if
there is no rational source match. This proves `RowChange.paired`.

For such paired rows, `normalizerEquiv` identifies the two transversals.
Write \(x,y\) for corresponding old and new representatives, with
\(z^{-1}xz=n^{-1}yn\) in twisted coordinates. Set
\(d=\omega_M(z)\omega(n)^{-1}\). The normalizer formula and rational
conjugacy give \(I_x(f)=d I_y(n f)\). Alignment preserves the twist
determinant. Both conjugations preserve the component index. The factor
law for the pair followed by rational conjugacy therefore gives
\(a_y=b A_x d\) for the two coefficients. Outside the new support the
scaled normalizer formula expresses each evaluation as one multiple of
the old evaluation on the inverse translate. `RowChange.permutation`
assembles these comparisons as a `Matching.RowPermutation`.
