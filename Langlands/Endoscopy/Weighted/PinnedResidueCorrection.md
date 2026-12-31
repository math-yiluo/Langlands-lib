# The sign of the corrected pinned product

In the comparison of Waldspurger §5.4 (5)–(6), pp. 154–155, the product of Mœglin–Waldspurger I.6.3 (13) fixes the absolute normalization. Changing the type 3 denominator as in Waldspurger, Errata §2, pp. 1–2, changes the explicit root product. Here is a way to tell when one can omit the compensating sign. This numerical criterion is a consequence of the signed norm character calculation in `DiagramResidueCorrection`.

Let \(q_F\) be the size of the residue field of the base field. Work with `CoveringLevi.MatchedRoots` and a finite normal splitting field embedded over the base in its separable closure. `SignedDoubled` requires the spectral norm and agreement on each doubled representative with a tame extension of the quadratic norm characters, with the trivial choice on asymmetric rows. The condition holds for the common signed data by `CoveringLevi.PinnedLieTarget.signedDoubled`. More generally `signedDoubled_of_characters` needs agreement with the constructed characters only on doubled rows. The matched data include \(p>2\).

`oddReversed` counts representatives once. A representative must be doubled, reversed by inertia, and have root field of odd residue degree. Write \(d\) for the cardinality of this set. `correction_modEight` computes the multiplier taking the corrected product to the absolute product as

\[
  \epsilon = \begin{cases}
   (-1)^d & q_F\equiv 3,5\pmod{8},\\
   1 & \text{otherwise}.
  \end{cases}
\]

Indeed, for a root field of residue degree \(f\), the residue field has size \(q_F^f\). Mathlib's `FiniteField.isSquare_two_iff` detects nonsquareness by the two classes \(3,5\) modulo eight. The quadratic character \(\chi_8\) takes value \(-1\) exactly on those classes, and \(\chi_8(q_F^f)=\chi_8(q_F)^f\). Thus the negative rows of `DiagramResidueCorrection` are exactly `oddReversed` if `negativeBase` holds and form the empty set otherwise. Multiplication gives the formula.

For a full transfer and its `ArithmeticReduction`, `residueSign` uses the splitting field embedding of that reduction. `at_source` transports an arbitrary diagram to a surviving source by \(a\) and identifies the weighted absolute value there with `correctedProduct` times \(\epsilon\). Given either the single-model condition `Direct` or the integral reference condition `Calibrated`, `comparison` follows this by the transporter of any refined class. It identifies the resulting expression with the rational Lie factor and identifies its embedded point with the point used for the integral. `corrected_iff` proves that omitting the sign in the weighted source formula works exactly when \(q_F\equiv 3,5\pmod{8}\) implies \(d\) even. This uses the nonzero product and weight in the existing correction equivalences. The sign test imposes no condition on the divisibility of the folding period by the residue characteristic.
