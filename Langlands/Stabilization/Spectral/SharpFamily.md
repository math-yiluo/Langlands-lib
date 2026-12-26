# The sum of projected transfers

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.8.1, pp. 1242–1243, equations (7) and (8), compare the
endoscopic sides before and after an auxiliary place is introduced.
`SharpFamilyStatement` formulates this calculation at a fixed infinitesimal
character \(\nu\), allowing any finite enlargement \(V\subseteq U\).
Here the finite-place sets in Lean are completed by all infinite places
using `places`.

For each index \(j\) of an `AdelicEndoscopicFamily` \(E\), `Sharp.Family`
specifies an `EndoscopicCharacter` and a linear form \(L_j\) on the
invariant tensor space. The form factors through the corresponding local
transfer components. At levels containing the ramification of the datum,
its value on a tensor must agree on every pure representative with the trace
at \(\nu\) of the transferred rows of that datum. These are individual
transfer assumptions. The statement also uses `E.Inputs`, including its
bounds on support and archimedean size. To apply this to the full relevant
endoscopic sum one uses an exhaustive family.

`Sharp.Family.value` sums the \(L_j\) with the global MW coefficients over
\(E(V)\), the finite set of data unramified off \(V\). At a large level this
sum equals the trace at \(\nu\) of `E.coefficients` on any pure representative.
Projection by \(\chi\in C(V)\) restricts the sum to the data whose global
sharp character equals \(\chi\). In (7) its value is unchanged if one adjoins
units at every new place and projects the enlarged tensor by the same global
character, even though \(E(U)\) can be larger. In (8) the sum of the projected
values over the finite set \(C(V)\) recovers the original value.
