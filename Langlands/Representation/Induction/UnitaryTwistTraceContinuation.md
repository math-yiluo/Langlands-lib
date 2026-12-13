# Continuation of induced traces from unitary twists

For an abelian group $A$, `unitaryEvaluation a` sends a homomorphism
$u : A \to S^1$ to $u(a)$, viewed in $\mathbb C$. The homomorphisms are
abstract. The separation argument of `CharacterSeparation.exists_discrete_character`
works already with values in the circle. An additive character to
$\mathbb Q/\mathbb Z$ detecting a nonzero element can be composed with the
inclusion into $\mathbb R/\mathbb Z$ and then the circle isomorphism. Consequently
distinct $a$ give distinct evaluations. Dedekind independence of monoid
homomorphisms now gives `unitaryEvaluations_linearIndependent`.

For a map $p : I \to A$ and finitely supported coefficients $c$ on $I$, if
$\sum_i c_i u(p(i))$ vanishes for every $u$, then the sums of the coefficients
in every fiber of $p$ are zero. Indeed these sums form `Finsupp.mapDomain p c`,
which is zero by the independence just proved. Thus one can replace $u$ by any
complex weight on $A$ in the vanishing sum (`linearCombination_eq_zero_of_unitary`).

`induced_distribution_eq_zero_of_unitaryTwists` applies this observation to
smooth induction from a closed cocompact subgroup $P$ of a totally disconnected
locally compact Hausdorff group with a left invariant measure finite on compact
sets. Fix an admissible representation of $P$, a Schwartz–Bruhat test and a
character $\chi : P \to \mathbb C^\times$ with open kernel, trivial on all compact
subgroups. Assume that the induced character on the test vanishes for every
unitary twist trivial on $\ker\chi$. Then it vanishes for the twist by $\chi$.

The finite expansion `exists_induced_distribution_twistCoefficients` uses the
same coefficients for $\chi$ and for all $u\circ\chi$ with $u$ a unitary character
of $\mathbb C^\times$. Each composite has open kernel containing $\ker\chi$,
so twisting preserves admissibility and compactness of the quotient gives
admissibility after induction. Apply the finite sum result with $p=\chi$ and
weight $z\mapsto z$. No continuity of $u$ on $\mathbb C^\times$ is required.
