# Restriction of the toral comparison to an arc

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, the comparison
of §2.4 is used over the disc in the construction of Proposition 3.8.2.
This module gives the pullback step for any commutative group scheme
\(J\) over the toral quotient with a comparison \(j\) to the fixed Weil
functor for the toral algebra and the character lattice.

Write \(R\) for the invariant ring, \(B\) for the toral algebra, and
\(a:R\to K[[t]]\) for the arc. The group `arcGroup a J` is the scheme
pullback of \(J\). The map `arcComparison a j` is
`FixedWeil.baseComparison` for this scalar extension. Its target uses
the action on \(K[[t]]\otimes_R B\), which agrees by definition with
`cameralAction a`.

`isIso_arcComparison` assumes that \(j\) is invertible on algebras over
every \(R\)-algebra in which the discriminant is a unit. If the
discriminant has nonzero pullback in \(K[[t]]\), it remains nonzero
in \(K((t))\) by injectivity into the fraction field. It is therefore a
unit there. Applying `FixedWeil.isIso_baseComparison` proves that
`arcComparison a j` is invertible on all \(K((t))\)-algebras.
The special fibre may still lie on the discriminant.
