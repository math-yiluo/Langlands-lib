# Projected differential families of averages

`integral_nilradical_zeroAverage` applies `parabolicFamilyConstantTerm` to the
smooth averages of a function annihilated by a projected cofinite central
ideal. This internal step implements the differential-family hypothesis used
in the argument of Harish-Chandra, *Harmonic analysis on real reductive groups
I* (1975), §18, Theorem 1, printed pp. 147–148.

Use the compact preimage of the kernel support with the measure induced by
Haar measure. `exists_smoothIntegral_of_right_translates` gives a smooth
function $F$ on $G$ restricting to the chosen average on ${}^0G$. Its central
equations include $D(Qz)F=0$ for $z\in I$, with $Q$ induced by projection onto
the zero Lie algebra. The family indexed by $b$ in the complex enveloping
algebra is the restriction of $D(Qb)F$. Commuting $z$ with $b$ kills the
member indexed by $zb$. In zero-group directions $Q$ fixes the generator,
yielding the required derivative rule at every real parameter.

Induct on products by real generators, sums and complex scalar multiples.
Every family member belongs to `zeroAverageSpan` because differentiating
an average along the projected real direction gives another average.
`zeroAverageSpan_facts` thus supplies rapid decay throughout the family.
The constant-term theorem for families at $b=1$ gives the asserted vanishing,
assuming the spherical estimate and a nonzero split zero direction.
