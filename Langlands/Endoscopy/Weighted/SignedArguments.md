# Inversion arguments for the two pinning comparisons

This calculation supplies the scalar identities of `SignedWords` for
the relative term in Mœglin–Waldspurger I.6.3(13). It uses the common
root coordinates of `DiagramInversionTransport` and
`DiagramDualTransport`. In each comparison the two word defects are
assumed to have the double product formulas for the following signs.

The outer sign is $(-1)^d$, where $d=2$ for a multipliable row and
$d=1$ otherwise. At root value $z=1$ the inner sign agrees with it.
At $z=-1$ in a multipliable row the inner sign is $-1$. Otherwise
the inner sign is $1$.

For either argument $f$ the ratio $f(z)/f(z^{-1})$ multiplied by the
outer sign divided by the inner sign gives $z$. On the geometric
side the proof first checks $z=\pm1$. Off these values, the ordinary
argument is $z-1$ and the multipliable argument is the reciprocal of
the adjusted square divided by $z+1$, meaning
$(z+1)/(c^2(z-z^{-1})^2)$. The adjustment $c$ cancels in the ratio.
On the dual side `WeilInversion.argument_ratio` gives the identity
using that the sign quotient squares to one.

For rows invariant under the unsigned permutations, `geometricCycle`
and `dualCycle` use these identities with the assumed word data and
regularity. Equivariance follows from field endomorphisms on the
geometric scalars and the trivial action on the dual scalars.
`geometricWords` and `dualWords` express the resulting cochains in
the form used for pinning transport, given the placement of the
respective points. The second expression divides out the inversion
product to recover the normalizer ratio.
