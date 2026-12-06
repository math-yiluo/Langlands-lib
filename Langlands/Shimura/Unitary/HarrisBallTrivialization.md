# Ball and compact coordinates of the Harris unitary group

Take the product of signature unitary groups with signature \((r,1)\)
at the distinguished index and \((r+1,0)\) at each other index. Write
\(G\) for the product, \(K\) for the compact stabilizer of the origin,
and \(s(z)\) for the reflection section of the negative-line ball.

`harrisBallTrivialization` is the homeomorphism \((z,k)\mapsto s(z)k\)
from the ball times \(K\) to \(G\). For \(g\in G\) its inverse has first
coordinate \(z=g\cdot 0\) and second coordinate \(s(z)^{-1}g\). This
second factor fixes \(0\) because \(s(z)\cdot 0=z\). Continuity follows
from the continuous ball action, the section, and the group operations.

`harrisBallSection_inv` uses the matrices of the reflection section, which
are their own inverses. The modular character is positive and takes an
involution to an element with square one, so right translation by \(s(z)\)
preserves left Haar measure. Right translation by \(k\) preserves the
measure by compactness of \(K\). The homeomorphism factors every right
translation into these two cases, proving
`harrisUnitaryHaarRightInvariant`. The regular Haar inversion theorem
then gives `harrisUnitaryHaarInvInvariant`.
