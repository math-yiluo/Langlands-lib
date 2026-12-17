# The regular adjoint quotient over a parameter

`RegularOrbitGerbeStatement` expresses the fibrewise neutralization in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2, Proposition
2.2.1, printed p. 31, for the split form and the untwisted Lie algebra.

Let \(G\) be an affine group scheme over a field \(k\) with a split
pinning and assume `GoodCharacteristic` for its root datum. Fix the
adjoint action on the Lie scheme, a characteristic map \(\chi\), and
a Kostant section \(\epsilon\) in the sense of `IsKostantSection`.
The regular open is invariant and contains the image of \(\epsilon\).
Use the restricted action on this open.

For each scheme \(T\) over \(k\) with parameter \(c:T\to\mathfrak c\),
`NeutralOverParameter` identifies the groupoid of fppf torsors for
\(c^*J\), where \(J=\epsilon^*I\) is `regularCentralizer`, with the
full subgroupoid of the regular quotient over \(T\) having invariant
\(c\). Concretely there is a fully faithful functor with this essential
image and natural frame maps over \(\epsilon(c)\). This is a statement
about the individual groupoids. It does not include coherence of the
functors under pullback or the twisted forms.
