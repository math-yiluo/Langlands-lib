# One auxiliary product for a first stable orbital germ

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.9.7, p. 932, prescribe the first descent near the identity in
$SI$. They invoke vol. 1, III.7.7, p. 408, after (4), where one lifts on
the distinguished rational class and kills the other branches. The sum in
vol. 2, VII.5.9, pp. 831–832, compares stable orbital integrals near the
identity. The Haar coordinates and stable sums over rational classes are
those of VI.5.6 (4)–(5), pp. 698–699.

`NonstandardSingleTestStatement` is a derived criterion for this argument.
Fix the comparison, common parameters, charts, auxiliary occurrence $L$,
branch sum $B$, local factors $M$ and product test assignment $t$ at the
same finite set of places. Assume `NonstandardLocalLiftStatement`, trivial
local component groups, separating operators, `M.Orbital` and `M.Products`.
The conclusion includes `B.Formula` for all product inputs and the following
stronger existence assertion `M.SingleTest`.

For **each** first Lie family $f$ there is a tuple $a$ of local auxiliary
classes. At each place every branch other than the distinguished one
vanishes on $a_v$, and the weighted local image equals the stable orbital
germ of $f_v$. Thus the total map takes the pure tensor of the $a_v$ to
`G.pure f`. The two stable classes of the descents of the single test
$t(a)$ have representatives extending the first and second products
$h,g$ supplied by $M$ on $a$. Both $h$ and $f$ match this same $g$ near
the nilpotent fibre. The local lifting argument divides by the distinguished
coefficient $d_v(b_v)^{-1}\delta_v(b_v)$, which is nonzero by positivity
of the tuple degree and the unit condition on the factors. No choice of a
linear section of the global test map is needed.

Equality of stable orbital germs does not assert pointwise agreement of
Lie tests. `Germs.Localizes` is an additional sufficient chart condition
for the latter extension problem. For any neighborhood of row tuples in
`CoveringChart.boxes`, each stable group row of a chosen extension is a
finite linear combination of products of Lie orbital integrals in that
neighborhood. The coefficients can depend on the group row and neighborhood
and are fixed before choosing the test family. They can include changes of
measure. This models cutting off a product in a small exponential chart.
For $f$ and $h$ as above, use a box where all their local orbital sums agree.
Their localized extensions then agree in the entire stable group quotient.
Adding the difference of those extensions to the first representative
preserves its stable class and replaces its pointwise exponential germ by
that of $f$. The resulting pair lies in `L.stablePairs` and in
`D.germPairs C E`, giving `D.Covers C E L.stablePairs`.

This module states the criterion. Its use at a geometric occurrence requires
the branch, descent and product hypotheses above. The extra cutoff property
is used only for the pointwise assertion. Neither the corrected coefficient
identity nor vanishing of its discrepancy is a hypothesis.

The registered volumes `moeglin-waldspurger-2016-twisted-stabilization-1`
and `moeglin-waldspurger-2016-twisted-stabilization-2` have SHA-256 digests
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d` and
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`, respectively.
