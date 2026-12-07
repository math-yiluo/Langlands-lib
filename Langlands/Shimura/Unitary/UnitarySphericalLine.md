# The spherical line and its Hecke character

The theorem `unitarySphericalLine` proves `UnitarySphericalLineStatement c hp ξ`. Write
$\nu$ for the unitary Iwasawa valuation `unitaryChartValuation c hp`, $J$ for the unitary
level, and $\chi$ for the evaluation `unitaryCocharacterEvaluation c ξ` of the cocharacter
group algebra. For a unitary point $g$ put $\phi(g)=\chi(\nu(g))$.

Assume that $\xi$ is unramified (`IsUnitaryUnramifiedCharacter c ξ`). This hypothesis is
used exactly once: by `unitaryChar_borelVal`, the value of $\xi$ on the torus projection
of a Borel point $b$ equals $\chi(\nu(b))=\phi(b)$. Additivity of $\nu$ under left
multiplication by Borel points then gives the left covariance
$\phi(bg)=\xi(b)\phi(g)$, and invariance of $\nu$ under right multiplication by $J$ gives
$\phi(gk)=\phi(g)$. Hence $\phi$ is a $J$-fixed vector of the principal series, and
$\phi(1)=1$ because $\nu(1)=0$. The Iwasawa decomposition $g=bk$ supplied by $\nu$ shows
that every $J$-fixed vector $v$ satisfies $v(g)=v(1)\phi(g)$. Therefore evaluation at the
identity is injective on the fixed space, and it is surjective because $\phi(1)=1$. This
gives the linear isomorphism with $\mathbb C$.

For the Hecke action, `heckeAct_apply` writes $(a\cdot v)(1)$ as the sum over left cosets
$qJ$ of $a(q)\,v(q)$. The fixed line formula turns each term into $a(q)\phi(q)v(1)$, and
`unitarySatakeCharacter_apply` identifies $\sum_q a(q)\phi(q)$ with the Satake character
`unitarySatakeCharacter c hp ξ a`. Injectivity of evaluation at the identity then gives
$a\cdot v=\text{(Satake character of }a)\,v$ on the whole fixed space.

The theorem `unitarySatakeCharacter_act_subquotient` transfers this scalar action to a
subquotient $\tau$ of the principal series, given as a subrepresentation $S$ with a
surjective intertwining map onto $\tau$. The inclusion of $S$ is injective, so $S$ is
smooth because the principal series is smooth. Since $J$ is compact and open, averaging
over $J$ lifts every $J$-fixed vector of $\tau$ to a $J$-fixed vector of $S$
(`fixedVectorsMap_surjective_of_complexAlgebra`). The inclusion and the quotient map both
commute with the Hecke action, and the inclusion is injective, so the Satake character acts
by scalars on the fixed vectors of $S$ and then of $\tau$.

Finally, `unitarySatakeCharacter_eq_of_subquotient` takes two unramified characters $\xi$
and $\xi'$ whose principal series both have $\tau$ as a subquotient, where $\tau$ has a
nonzero $J$-fixed vector $v$. Both Satake characters act on $v$ by scalars, and comparing
the two scalars on $v\neq 0$ gives equality of the two Satake characters.
