# The pairing on regular lifts for elliptic SL₂

The model in `CoverFactor` uses the root cover and pinned factor of
Kaletha, *Covers of reductive groups and functoriality*, (4.3.3)–(4.3.4)
and the proof of Proposition 4.5.1. This module derives its cohomological
interpretation for the explicit matrix coordinates. The splitting expression
uses Langlands and Shelstad, *On the definition of transfer factors*, §2.3.

Let $E=F(\omega)$ be quadratic with $\omega^2=d$ in characteristic zero.
A lift $p$ of the regular norm-one point $z$ gives a representative
$x$ with $x/\bar x=z^2$. The positive root datum `liftDatum` is
$x-\bar x=2\omega s$, where `rootScale` is $s=\operatorname{im}(x)$.
Its nonvanishing follows from `rootRepresentative_regular`.

For an embedding $\tau$ into a separable closure, put $u=\tau(\omega)$.
In `splittingMatrixOfDatum` the Weyl term for an embedding swap is
$\operatorname{diag}(2us,(2us)^{-1})\,n(t)$, where $n(t)$ is the Tits
representative for pinning scale $t$. Multiplication gives the term for
$2u$ and $st$. `splittingMatrixOfDatum_eq` proves equality for every Galois
element, since the other case has trivial Weyl term. Applying
`splittingBoundaryCocycle_matrix` gives `splittingBoundaryCocycle_lift`,
which identifies the full geometric image of the boundary of $4dst$.

For `LocalClasses d` and a matching $\delta$, `rootBoundary` is the quotient
of this splitting class by the boundary of $\delta_{01}/\operatorname{im}(z)$.
Changing $x$ multiplies $s$ by a rational norm by the definition of the
quotient by `scalarNorms`. `rootBoundary_eq` uses the norm boundary
isomorphism on both classes to prove independence of $x$ and $\tau$.

Over a nonarchimedean local field `rootBoundary_pairing` identifies values
of the pairing with `quadraticKappa` precisely by their equality in $\mathbb C$
to `pinnedRoot t p δ`. The calculation combines `quadraticKappa_pairing_div`
with `splitting_classSign` and `pinnedRoot_representative`. The orbital
class is defined here by its coordinate ratio. The result does not identify
an abstract Langlands–Shelstad transporter or pinning with these coordinates.
