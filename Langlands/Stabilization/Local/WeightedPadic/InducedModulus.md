# Haar scaling at the twisted origin

The coordinate $z$ of the inducing origin gives the continuous automorphism $e(x)=z\alpha(x)z^{-1}$ of the ambient group. The right action identity for the Levi chart shows that it restricts on the Levi image to the automorphism of the inducing space. On the radical it acts by the chart's automorphism at $1$.

The Haar preservation clause of `TwistedIwasawa.Statement` supplies preservation by the two given automorphisms of rational points. Unimodularity of connected reductive rational points accounts for the extra conjugation by $z$. Consequently the Haar character of $e$ on the ambient group is one, and the character on the Levi image is one by transport through `leviPointsEquiv`.

The restriction to the whole parabolic is constructed in Levi-then-radical coordinates. Multiplicativity follows from compatibility with the ambient action. The integration theorem `IsSemidirectDecomposition.haarChar_eq_mul` identifies the character of this restriction with the product of the two characters. Only the radical contributes. Its Haar character is the square of the root at $1$ by the chart pushforward identity and `InducedSections.haarScale`.
