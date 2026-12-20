# Transfer rows on rational twisted spaces

This specializes [Matching](../SimultaneousTransfer.md) to the two orbital
families [Source](Source.md) and [Stable](Stable.md) for one auxiliary
extension. The conventions are those of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.1.8 pp. 11–12, I.1.10
pp. 13–14, I.2.1 p. 28 and I.2.4 pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

## Which rows and which summands

For an auxiliary strongly regular point $\delta_1$ with projection $\delta$,
`NormData.rows` tests strong ambient regularity over the algebraic closure.
`locus` then takes all strongly regular rational points $p$ related to
$\delta$ as in [GeometricNorm](GeometricNorm.md). `Representatives` uses
[MatchingRepresentatives](../Weighted/RegularSupport.md) for the full group.
`MatchingFiniteStatement` asks for a finite transversal, assuming the
geometric uniqueness statement and finite geometric outer order in local
characteristic zero. For a nonempty locus one expects to use finiteness of
rational orbits in the geometric class, by local Galois cohomology of the
centralizer. An empty locus gives a zero row. The corresponding stable
orbital integral of a transfer must vanish there.

## Measures and factors

Use the same witnesses $t,x,y$ in the geometric relation for the points
and for the centralizer map. Thus $p=x^{-1}(te)x$ and
$\delta=y^{-1}(\xi(t)e')y$ in twisted notation. `LocalTransfer` requires
a continuous open homomorphism $f:G_p(F)\to H_\delta(F)$ with finite
kernel satisfying

$$
 y f(h)y^{-1}=\xi(x h x^{-1})
$$

in those torus coordinates over the algebraic closure. Here $G_p$ and
$H_\delta$ are the neutral centralizers. On an open neighborhood of the
identity where $f$ is injective, it must push the restricted Haar measure
to the measure restricted to the image. Global surjectivity on rational
points is unnecessary. `CompatibleMeasures` requires this local comparison
for every match and the specified transports by rational conjugation and
auxiliary central translation.

`Factors` supplies an absolute factor in $\mathbb C^\times$ on the pairs,
with the [bifactor](Bifactor.md) ratio and no $\Delta_{IV}$. Its extension
by zero satisfies, for $\epsilon_1$ stably conjugate to $c\delta_1$,

$$
 \Delta(\epsilon_1,g^{-1}pg)=\chi(c)^{-1}\omega(g)\Delta(\delta_1,p).
$$

This specialization assumes the law. One still has to construct the
endoscopic data giving the torus maps, characters, root terms and cycles,
and choose the absolute scale and compatible measures. The row construction
itself uses the values and the transversals. The law and the measure
conditions are hypotheses for its interpretation.

## Evaluation

`Factors.coeff` sums singletons in the space of finitely supported functions.
`Factors.matching` uses these coefficients for the actual test spaces,
given convergence. With $Z_p$ the full centralizer, `MatchingSumStatement`
asks for triviality of $\omega$ on $Z_p(F)$ for each match and the formula

$$
 d(\theta^*)^{1/2}\sum_p
 \frac{\Delta(\delta_1,p) I^{\widetilde G}(p,\omega,f)}
 {[Z_p(F):G_p(F)]}.
$$

The normalized orbital integral here uses the neutral quotient. The sum is
written with `Weighted.transferredRegularSum`. The second expression for
the same row uses `Source.fullIntegral` with the full quotient and drops
the denominator. These identifications use the [character and finite index
statements](Centralizer.md). The inverse index comes from counting rational
components, regardless of the order of the geometric component group.

`MatchingCovarianceStatement` asks for equality of the linear forms after
changing the transversals and translating the stable argument as above,
with scalar $\chi(c)^{-1}$. The source orbital character is inverse to the
source factor character, so it should cancel when changing representatives.
The stable test side has the corresponding law in `StableCovarianceStatement`.
None of these identities asserts existence of a test with the prescribed
stable orbital integrals.
