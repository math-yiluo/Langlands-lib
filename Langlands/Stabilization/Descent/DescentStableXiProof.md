# Transport of the fixed component quotient

`descentStableXi` proves `DescentStableXiStatement`. The component
factor occurs in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.3.2, pp. 788–789. The proof works with the
geometric centralizers of the rational representatives. It treats every
stable transporter and uses no quasi-splitness assumption on the
connected centralizers. Only the component factor is considered.

Let \(Z_a\) and \(Z_b\) be the full twisted centralizers. Given a stable
transporter \(x\) with \(b=x^{-1}a\theta(x)\), the isomorphism on geometric
points goes from \(Z_b\) to \(Z_a\). In the ambient group it is
\(\psi_x(y)=xyx^{-1}\).
`full_equiv` constructs the isomorphism using injectivity of both maps
to the ambient group. To transport the neutral subgroup, we apply the
connected family argument of `StableConjugacyProof`. Over \(\bar F\),
conjugate the universal point of the identity component at \(b\). The
resulting map to the full centralizer at \(a\) has connected image and
sends the unit to the unit. Its image lies in the identity component,
so the map lifts through that open immersion. Evaluation gives one
inclusion, and the reverse transporter gives the other.

`stableConjugacy` gives the identity
\[
 \psi_x(\sigma(y))=d_\sigma\,\sigma(\psi_x(y))\,d_\sigma^{-1},
 \qquad d_\sigma=x\sigma(x)^{-1}.
\]
By stability and `stableCentralizer`, \(d_\sigma\) is the product of an
ambient central point and a point
of the identity component. The first acts trivially by conjugation.
Normality of the identity component implies that conjugation by the
second preserves every component. Thus the full isomorphism commutes
with Galois action on cosets. `fixedEquiv` restricts the quotient
bijection to fixed cosets, checking the condition on all representatives.
For each representative \(y\), its image is represented by the unique
point of \(Z_a(\bar F)\) with ambient image \(\psi_x(y)\).

Finally, injectivity of the parameter map identifies the stable orbits
when the two parameters agree. Applying the bijection to a transporter
between their representatives gives equal orders. Substituting the
cardinality identity of `DescentRationalXiStatement` gives equality of
the products of the cohomological and rational factors. This use of the
count gives no separate invariance assertion for either factor.
