# Cancellation of scalar Haar measures

`PGL2HaarStatement` is the local measure comparison needed for the scalar
extension in Mœglin–Waldspurger, vol. 2, VII.1.11 (pp. 770–771) and
VII.4.2(i) (pp. 796–798), with the neutral orbital convention of vol. 1,
I.2.4 (p. 34). It applies over the real numbers and every $\mathbb Q_p$.

Write $G_1=\mathrm{GL}_2(k)$ and $U=Z_{G_1}(M)$. Their scalar quotients
are $G=\mathrm{PGL}_2(k)$ and $T$ respectively, with $T$ embedded in $G$.
The projective group carries the topology of the quotient by the centre.
The map $Ug\mapsto T[g]$ is required to be a homeomorphism. Indeed the
projection to $G$ is open and the inverse image of $T$ is $U$.

Fix the same scalar Haar measure $dc$ in both quotient formulas and take
any $dg_1,du$ realizing the compatible quotient measure $\nu$ in `Measures`.
`ScalarFormula` asks for the actual fibre integral of each nonnegative Borel
function to descend measurably and integrate to its original integral. The
statement asks for bi-invariant Haar measures $dg,dt$ realizing these scalar
formulas for $G_1$ and $U$, with the pushforward of $\nu$ compatible with
$dg,dt$ in the sense of `QuotientIntegration.IsCompatible`.

The origin of the comparison is integration in stages. Average first over
scalars in $U$, then over $T$, and finally over $U\backslash G_1$. The first
two integrations together are integration over $U$. Equivalently, after
averaging over scalars in $G_1$ the remaining two integrations must give
$dg$. One can lift functions of $G$ for this argument using a normalized
function along the scalar fibres. There is no finite-mass assumption on
$T$ and no quotient by the reflection. This identifies the measures on the
orbital spaces themselves. The global scalar sign in `PGL2Scalar` is a
separate stabilizer calculation.
