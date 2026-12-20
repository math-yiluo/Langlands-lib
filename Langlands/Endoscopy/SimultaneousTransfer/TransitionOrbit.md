# Changing auxiliary data on stable orbital classes

The change of auxiliary test functions in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.5 p. 38
and I.2.6 p. 40 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
descends to stable quotients. The following is a conditional derivation
in the coordinates of [Transition](Transition.md) with the orbital
integrals of [Stable](Stable.md).

Let $I$ identify the two downstairs twisted spaces, with underlying
group isomorphism $i$. A pair of strongly regular lifts $p,q$ is
`ChartIso.paired` when the base points correspond and the first base
point is strongly regular. `TransitionDensityStatement` asks for both
projections of this relation to contain dense open subsets of the
respective upstairs strongly regular sets. This permits the comparison
to avoid points where projection loses strong regularity while retaining
density after intersection with any dense set of matching rows.

`Transition.Aligned` requires the base map of the test transition to
agree with $I$. The group map $i$ transports the ambient Haar measures
and restricts to a measure-preserving isomorphism on the neutral
centralizers of corresponding projections. The discriminants agree,
the paired orbit points still correspond, and the multiplier $w$ is
constant along simultaneous rational conjugation and the simultaneous
geometric conjugations between rational pairs.

For convergent orbital families, `Aligned.individual` proves

$$
 I_2(q,Lf)=w(p,q) I_1(p,f)
$$

whenever the projections correspond. Indeed, $i$ induces a
homeomorphism of the two left quotients. The pushforward of the first
quotient measure satisfies the Weil formula for the second pair of
Haar measures by `isCompatible_map_equiv`. Hence it equals the chosen
second quotient measure by `IsCompatible.unique`. Pulling the integral
back, the test formula at conjugate lifts gives the constant factor
$w(p,q)$, and the discriminant hypothesis gives the same normalization.

For paired lifts, `Aligned.evaluation` uses `TransitionClassStatement`
to match transversals by simultaneous geometric conjugation. Coherence
and `StableCovarianceStatement` allow replacement of the second
transversal. The multiplier is constant across the reindexed sum, so
the identity persists for stable orbital integrals.

`Aligned.descent` uses `TransitionDensityStatement` and local constancy
of both stable orbital families. If the first stable family vanishes on
$f$, the second vanishes on $Lf$ on a dense set and hence everywhere.
The converse uses the other dense projection and the fact that every
multiplier is a unit. Thus the test equivalence maps one common kernel
onto the other and gives a linear equivalence of the stable quotients.
It has the paired evaluation identity on every quotient class, and its
action on the classes of tests determines it uniquely.
