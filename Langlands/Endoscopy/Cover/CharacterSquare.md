# Identifying two double covers by a character square

`CharacterSquareStatement` is a criterion for the root character
identification used in the torus calculation of Kaletha, *Covers of
reductive groups and functoriality*, arXiv:2209.14357v2, Proposition 4.5.1,
pp. 66–67. It is derived from the parameter formalism and exactness of
double covers.

Fix the ordinary torus correspondence $L$, bounded cochain lifts and
`TorusCoverAt`. Assume `RelativeCharacterStatement` and
`WeilEvaluationStatement`. For a double pushout $R$ representing $t$ and
a continuous parameter cochain $r$ for $t$, there is a unique genuine
character $\chi$ with that parameter. The pointwise square $z=r^2$ is an
ordinary cocycle, and
$$
 \chi(l)^2=L(z)(\pi_R(l)).
$$

Let $E$ be any other extension of the same point group by the signs, with
an algebraic genuine character $\theta$. Then
$$
 \theta(v)^2=L(z)(\pi_E(v))\quad\text{for all }v
$$
is equivalent to the existence of a unique group isomorphism $e:R\to E$
over the base that fixes the signs and satisfies $\chi=\theta\circ e$.
`IdentifiesCharacters` expresses these three requirements. In particular
the test on $E$ uses only the ordinary correspondence. No topology on $E$
or continuity of the isomorphism is required or asserted.
