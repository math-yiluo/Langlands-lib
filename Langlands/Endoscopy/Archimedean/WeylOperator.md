# The operator line of a Weyl stabilizer element

Waldspurger, *La formule des traces locale tordue*, §1.11, p. 24 defines
the ordinary self-intertwiners used to form the R-group. This construction
enters the elliptic parameters in Mœglin–Waldspurger IV.1.2, p. 429 through
the ordinary reflection subgroup in Waldspurger §2.11, pp. 45–46.

Let $M$ be the full Levi of $P$, let $\sigma$ be a unitary irreducible
discrete series of $M$ with split exponent $\nu$, and write $\pi$ for its
normalized induction. `Induction.StabilizerLift` consists of a normalizer
element $g$ and a unitary $L$ satisfying
$\sigma(gmg^{-1})L=L\sigma(m)$ on $M$. This is the convention
$L\circ {}^g\sigma=\sigma\circ L$.

`Induction.IsWeylOperator` asks for such a lift of the coset $v=gM$.
The conjugate chamber is specified by the image of the exponential of
the regular element. With $U$ the positive unitary transport for
$\operatorname{Ad}_g,L$ and $J$ a strongly specializing unitary
intertwiner from that chamber back to $P$, the required formula is
$$Z=\pi(g^{-1})JU.$$
In the left translation model with $F(x)=e(x^{-1})$, transport sends
$F(x)$ to a positive multiple of $L F(g^{-1}xg)$. Moving $\pi(g^{-1})$
through $J$ therefore gives a positive multiple of $L F(xg)$ before
applying $J$. In the source variables this is the argument $g^{-1}y$
of $e$ in the translation $\gamma(g)$ on pp. 21–22. The positive
normalization is specified here by unitarity.

Assuming `DiscreteParabolicChangeStatement` for the indicated universes,
`Induction.WeylOperatorStatement` concerns connected real points in the
sense of `IsConnectedRealPoints`, of inner type. It states that the cosets
admitting an operator are exactly `weylStabilizer`, each such operator
commutes with $\pi$, and all operators for one coset are its circle
multiples, with unique phase. The statement allows arbitrary parabolic
pairs satisfying its hypotheses. It concerns the projective ambiguity
for each coset separately. It specifies neither multiplicative choices
of normalizing factors nor a commutant basis.
