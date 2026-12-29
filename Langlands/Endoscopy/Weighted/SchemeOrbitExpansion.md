# The orbit expansion for a coarse scheme with a group action

Let $G$ be a commutative group scheme of finite type over a finite field $k$
acting on a separated finite type $k$-scheme $X$. Write $\sigma$ for geometric
Frobenius on geometric points of either scheme. For $p\in G(\bar k)$,
`TwistAverage.geometricTwist` acts on $X(\bar k)$ by
$$x\longmapsto \sigma(p)^{-1}\cdot\sigma(x).$$
A fixed point satisfies $x=p\cdot\sigma^{-1}(x)$. The inverse and the
Frobenius on $p$ thus convert the arithmetic twist to a geometric twist.

`TwistAverage.card_eq_arithmeticCount` takes a groupoid with finite
automorphism groups and isomorphism classes parametrized by $X(\bar k)$.
Suppose an endofunctor induces the displayed map and a `PointFibres`
category is equivalent to its fixed groupoid. Then the cardinality of
that category is the arithmetic twist count. Indeed, `schemeAverage`
gives finiteness of the fixed set. `CoarseClasses.fixedMass` computes
the mass of the fixed groupoid and `stableCard_equivalence` transports
it to the given category. The equivalence `reverseTwist` changes the
fixed point equation to the arithmetic convention.

For `InvariantCut.OrbitExpansion.ofScheme`, identify the Frobenius
coinvariants of $G(\bar k)$ with the additive class group $S$ and choose a
representative $r_l$ for each class $l$. Assume the centralizer scale
identity, face orbit data $O_l$, and such fixed groupoid equivalences for
all their point categories, using the twists attached to $r_l$. For each
character $\psi$ of $S$ take operators $F_\psi$ restricting Frobenius to
the compactly supported cohomology spaces of `arithmeticCharacter`.
The table in the resulting expansion is the alternating trace of these
operators transported to $\mathbb C$ by the given field isomorphism.

The proof applies `arithmetic_expansion`. Its Frobenius operators coincide
with the supplied ones by equality after inclusion into the ambient
cohomology in each degree (`characterFrobenius_unique`). Hence the Fourier
sum with multiplier $\psi(l)$ gives the arithmetic count at $r_l$, which
the preceding comparison identifies with the cardinality in $O_l$.
The construction assumes the geometric realizations of the orbit data.
