# Pinning and the adjacent Whittaker equation

AGIKMS v3, §2.6, compares the representative for the chosen splitting with the representative for the splitting with negated simple root vectors. In (S1′) the conjugate additive character enters both the inverse Weyl constant and the gamma factors. In (S2′) it enters only the gamma factors. This module computes the effect on an outward step in the chamber reduction of §§2.1–2.3. It works in the Artin model of the factors, with the identification of Shahidi and Artin factors and the validity of (S1′) left as separate inputs.

For a step from \(Q\) to \(R\), `fieldSign` is the product \(b\) of the signs of the base fields in `edgeFields Q R`. The list counts reduced roots with multiplicity. The quadratic top field of a unitary root contributes a squared sign, hence one, by `InversionField.weyl_conjugate`. The other product \(d\), `detSign`, takes the determinant at the chosen reciprocity lift of \(-1\) for each separating weight. A weight with its full exponent already inserted can be treated as a grade of index one. Applying `GradedPair.grade_opposite` separately at those exponents and multiplying gives the determinant factor for the entire gamma product.

Write \(C\) for `scaledGamma` with this field list, \(C'\) for `conjugateGamma` and \(C''\) for `mixedGamma`. The two calculations yield
\[
 C'=(d/b)C,\qquad C''=bC'.
\]
They use no cancellation of a meromorphic value. The interpretation as the fields of a step uses the outward and minimality conditions of `CrossedFields` and `IntervalTests`. The product calculations themselves hold for arbitrary \(Q,R\).

`WallChart` specifies a lift carrying \(R\) to the Weyl target, a central change of representative, and Whittaker functionals on the two induced representations. The target test on \(R\) is the pullback by left translation. The chart requires that the inverse central element act in normalized induction by \(d/b\). Identifying that action for a particular pinning is an additional representation-theoretic obligation.

`WallChart.integrals` starts from the unnormalized integral on the common Levi model, as in Appendix A.6. Uniqueness of the transported parabolic identifies \(R\) with the pullback. The original Weyl operator is left translation of that integral, and inverse translation constructs the shifted operator. The common-Levi and shifted measures each push forward to the original Weyl measure. The proof uses these two measure identities to verify both integral formulas.

On an input translated by the central element, `shifted_target` recovers the original target test on the common-Levi operator, while `shifted_source` multiplies the original source test by \(d/b\). `coefficient_iff` cancels this unit and uses surjectivity of translation for the converse. The equivalence also holds algebraically for the specified operators away from the convergence region. Under the shifted (S1′) equation, `mixed_iff` evaluates on one input with nonzero source to prove that the shifted (S2′) equation holds exactly when \(b=1\).
