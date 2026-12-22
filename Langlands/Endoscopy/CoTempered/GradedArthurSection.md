# The common-Levi section for the two-grade maximal line

`Series.gradedSection` constructs an `ArthurSection` for $P$ and
$Q=w^{-1}Pw$ from an induced series, a lift $w$, a measure on the Weyl
quotient, a continuous additive real direction on the Levi and an
`ArthurBlock`. The additive character and its self-dual measure are
fixed for both grades. This construction combines the normalization
of §1.7 with the factorization before Lemma A.6.1 of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, pp. 24–26 and 151.
The application is the maximal line in Theorem 6.5.1, Step 4.

## Height and quotient measure

For the direction $a$ put $b(p)=a(\operatorname{pr}_M p)$. We use the
height $b(p)$ for $x=pk$, with $k$ in the compact open subgroup of the
series. The proof checks independence of the decomposition. On the
compact subgroup $P\cap K$, $b$ attains a maximum. Multiplying a maximizer
by any member of this subgroup shows that its $b$-value is nonpositive.
Applying the same bound to the inverse gives the opposite inequality.
Two parabolic factors for $x$ therefore have the same $b$-value.

The measure on the common-Levi quotient is `LiteralInverse.sameMeasure`,
the image of the Weyl quotient measure under inverse conjugation.
`LiteralInverse.same_preserves` gives the required pushforward identity
for conjugation by the chosen lift.

## Two grades and the domain of comparison

Let $X$ be the mixed grade induced to the base field and $Y$ the pure
grade of the block. For line coordinate $z$ and factor coordinate $t$,
the functions in `GradedSection` are

$$
 L(z,t)=L_X(t+z)L_Y(t+2z),\qquad
 \epsilon(z,t)=\epsilon_X(t+z)\epsilon_Y(t+2z).
$$

The region with bound $d$ consists of $\Re z>d$ where both $L(z,0)$ and
$L(z,1)$ have nonzero Euler denominators. For each $t$, shifting the two
Euler denominators, doubling the argument of the second and multiplying
gives an entire denominator which is not identically zero. The regular
locus is open. The denominators at $t=0,1$ are simultaneously nonzero in
a punctured neighborhood of any prescribed point. Taking the point to
the right of both $d$ and $c$ proves overlap with every right half-plane
$\Re z>c$. The epsilon factors take values in the units.

`GradedSection.factor` expands the modified gamma and divides by the
epsilon value at one half to give `arthurSameLevi`. Applying
`arthurMultipliers` supplies the entire left scalar and its product
formula with the common-Levi multiplier. With `IsLine` for $a$,
`Series.matches_gradedSection` thus gives all the compatibility data for
`Series.MatchesArthur.packetValue`. This does not assert convergence
for arbitrary $d$. The application uses a bound at which the common-Levi
regularity hypothesis holds and the Weyl family has its own convergence
half-plane. No evaluation of an individual Euler factor at a pole is
used to identify the special value.
