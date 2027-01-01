# Stable integrals of a target constant term

The transfer and Levi comparison of Arthur, *A stable trace formula I*, §10, pp. 139–140, involves taking a constant term on the transfer target. The stable orbital integral sums the classical integrals over rational conjugacy classes with the weight of the stable base point, as in §1, (1.6), p. 21. This module derives the effect of the target constant term on that sum from parabolic integration and hypotheses on regular classes.

`TargetLevi d b z q` fixes a parabolic chart sending the Levi base point $z$ to the ambient point $q$. The chosen Levi representatives have regular lifts given by the chart inclusion, with common Iwasawa and centralizer measures as in `Parabolic.Common`. Their images are assumed geometrically conjugate to $q$, to reflect rational conjugacy, and to cover the ambient representatives up to rational conjugacy. For each representative $s$, assume the radical substitution with absolute Jacobian $d_s$ and the weight identity
\[
 w_B(q)=w_D(z)\,\delta_P(s)^{1/2}d_s.
\]
Here the chart field `root` gives the half modulus. The weight identity uses the base points even if a different representative is used in an individual integral.

`align` chooses an ambient representative conjugate to each lifted point. Reflection and uniqueness in the Levi give injectivity. Coverage and uniqueness in the ambient group give surjectivity. Thus the chosen transversals need no prior identification. `value` uses `Parabolic.Common.classical` to compute the classical integral of the constant term, absorbs the two scalars by the weight identity and uses coherence of the ambient measures to change representatives. Summing over `classes` gives `stable_value` for the normalized sum.

At infinity `jointClasses` takes the product of these bijections. `joint_value` applies `Parabolic.joint_classical` to the full test on the tuple of components. Rational conjugacy changes the tuple of representatives by `InfiniteData.Integrals.classical_conj`. The product of the local scale equations changes the normalization. `joint_stable` reindexes the sum by `jointClasses`. These results require the ambient test to be continuous on the indicated component and the smaller test to equal the parabolic constant term there. They allow joint tests that do not factor over the infinite places.
