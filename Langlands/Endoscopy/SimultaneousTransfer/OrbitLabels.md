# Relative characters and the regular target orbits

`RelativeLabel.byCharacter` and `fullVariation_of_relativeLabels` use row diagrams witnessed by geometric data with the [torus correspondence](../TransferFactor/ToralRelativeStatements.md). The definition of `RelativeLabel` itself is an equality of values on classes.

This is a criterion for the regular inversion of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.9 pp. 91–92, in the local argument for I.4.11(i) and I.4.12 pp. 95–101. Fix a regular source point \(p\) and an anchor row \(b\) through it. Write \(S\) for the group of rational classes in the geometric class of \(p\). The construction uses the full twisted centralizer and does not require triviality of the source character.

`RowAt.RelativeLabel r b χ` means that the quotient of the two normalized factors on each class \(a\) equals \(\chi(a)\). Here \(\chi\) multiplies the factor of the anchor row. This convention agrees with `ByCharacter` and `ChangesBy`. The label restricts the character of the full cohomology group to \(S\). With row diagrams, a character extending the label gives the original shift by `shift_iff_classRatio`. Extension from the finite subgroup gives all relative labels at some anchor from `FullVariation`. Conversely, a row with diagrams realizing each relative label at an anchor with diagrams suffices for `FullVariation`.

For a common parameter chart, `ClassChart.OrbitLabels` requires two geometric facts.

* Every row orbit over the parameter of \(p\) has a representative through \(p\) with a relative label at \(b\).
* If the quotient of two rows through \(p\) is one on all rational classes, the rows lie in the same orbit.

Choose a labeled lift for each orbit. Equality of two chosen characters gives a trivial quotient by cancellation through the anchor, hence equality of the orbits. Under compatibility the quotient is invariant under row moves, so every row through \(p\) has the character assigned to its orbit. For surjectivity, the anchor \(s\) supplied by full variation may differ from \(b\). If its assigned character is \(\xi\), realize \(\chi\xi^{-1}\) relative to \(s\). The product law for quotients gives \(\chi\) relative to \(b\). This proves `equiv`, and `equiv_iff` identifies the value on any row through \(p\).

When the full centralizer is a torus, `components` composes this bijection with the inverse of `RegularModel.centralQuotient`. Thus, relative to the anchor, the orbits correspond to components of the fixed dual torus modulo the image of the fixed dual center. The character attached to a fixed dual point by the latter equivalence is given in `RegularModel.centralQuotient_apply` by restriction of the descended Tate pairing.

`count` uses equality of orders for a finite abelian group and its complex character group. `regularFiber` applies the resulting equality to `regularFiber_of_count`, assuming the row laws, compatibility, existence of top transfers, avoidance of the closure of proper Levi parameters and regular lifts over the parameter. The two geometric hypotheses of `OrbitLabels` and full variation remain inputs to this criterion.
