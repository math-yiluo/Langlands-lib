# The Weyl element of a Levi transition

`LocalMatching.Automorphisms.weyl` recovers the homomorphism to the
[rational twisted Weyl group](RationalNormalizer.md) from the source
charts of a group of transitions. This construction is motivated by the
projection in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.3.2 p. 59, using the centralizer comparison and the
Weyl quotient of I.3.1 pp. 55–57 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

Let $M$ be the source Levi of $G$ in the specified coordinates. The
representatives form a group $R$ as in
[TransitionCompatibility](TransitionCompatibility.md). `Lifts` requires
that for each $g\in R$ some rational twisted normalizer $n$ induces its
source chart by left conjugation and gives scalar $\omega_G(n)^{-1}$.
The convention for the scalar is explained in [PairAction](PairAction.md).
No compatibility of the chosen lifts with multiplication is assumed.

## Independence and multiplication

`SourceLevi.weyl_eq_of_at` needs only agreement of the two chart maps
at **one** point regular in both spaces. If $n,m$ agree there, then
$n^{-1}m$ stabilizes its image in the ambient twisted space. The
[full centralizer equality](LeviCentralizer.md) puts $n^{-1}m$ in $M(F)$.
Thus the classes of the two lifts agree. The matching locus has a point
by the hypotheses on the representatives, giving a regular point in the
Levi. [Density of the common regular locus](NormDensity.md) then supplies
such a point regular in both spaces.

The product of lifts induces the composite chart map by the formula
for twisted conjugation and injectivity of the Levi embedding. The
identity acts trivially by the group law and injectivity of the chart.
Consequently passing to Weyl classes defines a homomorphism, independent
of all lift choices by `weyl_of_source`. Its image is a subgroup of the
[finite rational Weyl group](WeylAction.md).

## Kernel

`mem_ker_iff` characterizes the kernel by rational twisted inner
conjugation on the source. If the lift is in the Levi, write it as the
image of $b^{-1}$. Its chart is $x\mapsto b^{-1}x\alpha_M(b)$ and the
scalar is $\omega_M(b)$ by restriction of the source character.
Conversely, such an action agrees with that of the image of $b^{-1}$,
so the Weyl class is trivial. Any two choices of $b$ differ by a
stabilizer at a matching point, where the factor law forces the
character to be trivial. This proves `inner_source` for each such $b$.

`LocalFamily.Transitions.lowerWeyl` applies the construction at each
lower label using the given lifts, independently of the ambient
occurrence. The result describes the kernel and image for the supplied
representatives. Identifying them with particular groups of endoscopic
data requires a description of those representatives.
