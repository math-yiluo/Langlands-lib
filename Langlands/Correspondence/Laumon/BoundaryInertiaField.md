# The open part of an inertia-invariant neighbourhood

Let \(R\) be a Dedekind affine chart of an integral curve with function
field \(K\). Write \(B\) for its integral closure in a separable closure
\(\Omega\), \(Q\) for a place above a closed point \(z\) of the chart, and
\(A=B_Q^{I_Q}\) for the inertia invariants. The generic lift from
\(\operatorname{Spec}\Omega\) to \(\operatorname{Spec} A\) factors
through the spectrum of the inertia fixed field \(\Omega^{I_Q}\).

Every prime of \(A\) contracts to a prime of \(R\) contained in the
maximal ideal \(p\) of \(z\), since elements outside \(p\) are units in
\(A\). The only possibilities are zero and \(p\). For a nonempty open
\(U\) omitting \(z\), the inverse image of \(U\) is therefore the basic
open of any nonzero \(a\in p\). The localization theorem
`Ideal.isLocalization_away_inertiaInvariants` identifies this open with
\(\operatorname{Spec}\Omega^{I_Q}\). If \(U\) contains \(z\), the whole
neighbourhood maps into \(U\). The two pullback lemmas record these
comparisons with their maps to \(U\) and to \(\operatorname{Spec} A\).
They supply the neighbourhoods for the stalk computation in Laumon
(1987), (2.2.1), pp. 155–156.
