# Conjugation invariance of the rational indicator

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–13, uses a rational class in (1.4) and chooses a conjugating
adele for (1.5). Here we check that the [indicator](Weights.md) used
in the first formula is independent of the section representing the class.

Over a characteristic-zero field, an isomorphism $e:G\to H$ takes the
full point centralizer of $x$ to that of $e(x)$. Applying the identity
component to the isomorphism of representing objects gives
`neutralIsoOfIso`. Its compatibility with the two inclusions is
`neutralIsoOfIso_fac`. A central cocharacter of $H_{e(x)}$ pulls back
along this isomorphism to a central cocharacter of $G_x$. If $x$ is
elliptic, its composite with $G_x\to G$ is central. Transporting it
by $e$ proves ellipticity at $e(x)$. In particular this applies to the
inner isomorphism of any rational point.

Over a number field, if $g$ conjugates $x$ into the given levels away
from $S$, then $ga^{-1}$ does the same for $axa^{-1}$, with $a$ viewed
diagonally in the adeles. Applying both arguments in each direction
gives `invariantWeight_eq_of_isConj` for any levels and any finite $S$.
