# An ordered flag integral with a prescribed compact orbit mass

`FlagCompact.Ordered.fromMass` combines the [measure comparison](FlagVolume.md)
with [`FlagCompact.Ordered.integral`](OrderedFlagIntegral.md) for a change of flags
in AGIKMS, Theorem 6.5.1. It assumes the same relative-root order comparisons,
lift and representation data. Its only measure input is a positive finite mass $c$.

Let $A$ be the source radical and $B$ the radical of the target pulled back by the lift. `FlagCompact.change_radical` identifies $B$ with the geometric radical image for the pulled-back presentation. Applying `FlagCompact.radical_cover` to each presentation gives both compact open covers. The common compact $K$ then supplies reference Haar measures on $B$ and $A\cap B$. `FlagCompact.Ordered.fromMass` scales the first by $c$ and uses `flagVolume` on $(A\cap B)\backslash B$. The compatibility, right invariance, local finiteness and positivity used in the continued integral follow from these constructions.

`fromMass_chamber` applies `integral_chamber` to these compatible measures. Every fixed shift of a strict ray eventually lies in the open region before excluding the zeros of the scalar denominator.

The resulting family has the specified change of flags. Its scalar on its domain is the indicated regular numerator divided by the regular denominator, which is nonzero there. For every parameter in this domain, `fromMass_orbit` gives mass $c$ on the image of $K\cap B$. By `fromMass_measure`, a nonzero regular measure on the same left quotient that is invariant by right translations and has this mass agrees with the integral's measure. The value of $c$ for particular self-dual coordinates and the scalar's behavior at the marked parameter remain separate computations.
