# Localization on global rigid cocycles and classes

The construction in `Langlands.Endoscopy.Rigid.Global` follows T. Kaletha,
*Global rigid inner forms and multiplicities of discrete automorphic
representations*, `kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.6 pp. 43–44, (3.19)–(3.20) and the central coboundary quotient on p. 44.

## Data of the maps

Write $E$ for a [global extension](Cohomology.md) and $W$ for a
[local extension](../Gerbe.md) at $v$. The change of field on the band in
(3.20) is the [isomorphism `extendBand`](GeometricLocalization.md). After
identifying the pushout along this isomorphism with the pullback, a map
from $W$ into the pullback over $\Gamma_v$ is equivalently a continuous
homomorphism $L:W\to E$ lifting $\operatorname{decomp}_v$. `LocalizingMap`
requires in addition that the induced map on kernels be
$\operatorname{extendBand}^{-1}\circ\operatorname{loc}_v^P$.
The construction takes such an $L$ as input. Its existence for the specified
extension classes requires the compatibility used in (3.20).

`CoefficientMap` gives the map $f$ on geometric coefficient groups, in the
application $G(\bar F)\to G(\overline{F_v})$. It must intertwine the local
action with the action through the decomposition map and carry the given
subgroup `Z` into the local subgroup `D`.

## The two levels of localization

For a global rigid cocycle $z$, `localizeCocycle` gives the
[local rigid cocycle](../Cohomology.md)

$$w\longmapsto f(z(L(w))).$$

The projection condition on $L$ and equivariance of $f$ give the left
cocycle identity. The composite is locally constant by continuity of $L$.
On the kernel its value is `localizeHom` applied to the restriction of
$z$. This homomorphism is algebraic in the local sense. Indeed, the global
restriction factors through some $P_i$ by
[finite factorization](FiniteFactorization.md), and the projection of the
geometric localization to $P_i$ factors through $u_{i,v}$.

`localization` gives (3.19) on classes, since a change of representative
by $a$ maps to the change by $f(a)$. `restriction_localization` proves
commutativity of the right square following (3.19), with the map on
invariant homomorphisms induced by the same maps on kernels and coefficients.

## Ambiguity of a localized cocycle

Write $p$ also for its image in $E$ under the kernel inclusion. If
$L'(w)=p^{-1}L(w)p$, the cocycle law and the trivial action of the kernel
give `localizeCocycle_conjugate`. With $a=f(z(p))\in D$ it reads

$$f(z(L'(w)))=a^{-1}f(z(L(w)))\,\overline w(a).$$

For a Galois stable central $D$ the change is multiplication by
$a^{-1}\overline w(a)$, an inflated $D$-coboundary. The relation
`centralSetoid` permits only changes by elements of $D$ and composes them
by multiplication. `localizationModCenter` retains the class modulo this
relation. `forgetCentralQuotient` maps it to the ordinary local rigid class.
For band-conjugate maps the first class is unchanged by
`localizationModCenter_congr`, hence `localization_congr` gives equality
of the maps on cohomology. Conjugacy of arbitrary choices uses the local
vanishing assertion of Proposition 3.4.5.
