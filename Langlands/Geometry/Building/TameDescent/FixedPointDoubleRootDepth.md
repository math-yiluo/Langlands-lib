# The doubled-root intersection in a weighted restricted root filtration

Write \(W_{\alpha}(d)\) for `torusRestrictedDepthFiltration` on the upper
roots whose restrictions are positive integral multiples of \(\alpha\).
When \(\alpha\) is a lower root and \(2\alpha\ne 0\), the theorem
`torusRestrictedDepthFiltration_inf_doubleRootGroupPoints` identifies
\(W_{\alpha}(d)\cap U^H_{2\alpha}(K)\) with \(W_{2\alpha}(2d)\). Here
\(U^H_{2\alpha}\) is the upper root group for the lower torus homomorphism.
The setting includes the equivariant apartment map and its torus square,
and every upper root restricts to a lower root.

At ordinary depth \(r\), use the apartment translation that shifts every
upper root over \(m\alpha\) by \(mr\). A root restricting to \(m(2\alpha)\)
then shifts by \(m(2r)\). Both weighted subgroups become intersections of
actual restricted root groups with the same full point fixer. The inclusion
\(U^H_{2\alpha}\subseteq U^H_{\alpha}\) gives the desired intersection by
associativity of subgroup intersections. The strict case uses membership
in directed unions, with the change of real parameter \(s\mapsto 2s\).
The infinite-depth subgroups are trivial.

If \(e\le 2d\), the upper weighted term \(W_{2\alpha}(e)\) contains
\(W_{2\alpha}(2d)\) and lies in the actual \(U^H_{2\alpha}(K)\). This proves
`torusRestrictedDepthFiltration_inf_double`, the equality
\(W_{\alpha}(d)\cap W_{2\alpha}(e)=W_{2\alpha}(2d)\).

These comparisons supply the intersection in the weighted root-depth step
of Kaletha–Prasad Proposition 12.8.5, printed pp. 462–463 (PDF pp. 493–494).
The ordinary calculation uses the valuation translation of Lemma 6.1.6,
printed p. 200 (PDF p. 231), and the root group and point-fixer comparison
from Proposition 7.3.12, printed pp. 250–252 (PDF pp. 281–283). Extended
values use corrected §1.6 (November 2024 corrections, PDF pp. 21–22).
