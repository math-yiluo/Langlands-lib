# A canonical separated open

For a morphism of schemes $f:X\to S$, write $D$ for the image of the
relative diagonal in $X\times_S X$ and $p_1$ for the first projection.
`Langlands.AlgebraicGeometry.stableSeparatedOpen` is the open
\[
  U_f=X\setminus\overline{p_1(\overline D\setminus D)}.
\]
`StableSeparatedOpenStatement` asserts that $U_f\to S$ is separated,
that $U_f$ is dense if $X$ is quasi-compact, and that its formation
commutes with universally open base change. The last assertion is for
any cartesian square, so it includes invariance under isomorphisms over
$S$ by taking the identity change of base.

These properties follow from the geometry of the diagonal. On
$U_f\times_S U_f$ the image of the diagonal is closed by construction,
and a scheme diagonal is an immersion. For density, take a finite affine
open cover of $X$. For each $z\in\overline D\setminus D$, choose a
member $V$ containing $p_2(z)$. The point $z$ lies in the closure of
the diagonal of $V$, since $p_2^{-1}(V)$ is open. Thus $p_1(z)$ lies
in $\overline V$. It cannot lie in $V$ because $V\to S$ is separated.
Hence the removed set lies in a finite union of closed nowhere dense
sets $\overline V\setminus V$.

For a universally open base change the maps to $X$ and to $X\times_S X$
are open and continuous, so inverse image commutes with closure. The
diagonal image pulls back to the diagonal image, and the first projection
commutes with inverse image along the base change. Both image assertions
use the existence of a point in a scheme fibre product above any pair of
points over the same point of the base.

This is a geometric reduction for the finite type hypothesis in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 8.1.6,
p. 138. Over a field, the construction gives a separated open stable
under automorphisms even after a field extension. It allows the use of
localization with a closed complement preserved by the same symmetries.
The construction is derived here independently of that proposition.
