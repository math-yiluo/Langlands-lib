# Simultaneous matching of regular parameters

`pairedMatching` proves [`PairedMatchingStatement`](PairedMatching.md).
The two fields have residue cardinality $|k|$. The bound on
$p=\operatorname{char}k$ depends only on the two ranks and the isogeny.

## Compatible coordinates

Since $k$ is finite, $p$ is prime. Put $N$ equal to the larger character
rank. In `pairedPrimeBound_conditions`, the inequality
$p>\texttt{eventualBound}(N)$ gives the lower bound on $p$ in
`WaldspurgerGood` and the root tests by `rootPrimeTests_of_lt`. The other
inequality $p>\texttt{parameterModulus}(\psi)$ excludes divisibility by
$p$ because the modulus is positive.

In each field `labellingInputs` supplies `tameFrameExistence`,
`tameGrading`, `tameQuotient` and the two instances of `regularLabelling`.
Applying `pairedLabellingExistence` now gives a common surjective residue
quotient with open kernel and the required unramified quotient over the
second field. The frames, gradings and quotient compatibilities give the
two `LabelField` witnesses.

## Matching for every compatible choice

Start afresh with any compatible `P,Q`. Applying `parameterPrime` to
their tame frames gives the good prime conditions and the geometric
unit tests. `LabellingInputs.paired` constructs labellings in these
coordinates. By `mapsRegularParameters_unique`, the maps $j,j'$ under
consideration agree with the two transport maps of these labellings.

Write $f,g$ for the first datum's labellings over the two fields and
$u,v$ for the second datum's. By `IsRegularLabelling.matches_iff`, the
existence of a common label for $b,c$ is equivalent to $f(b)=g(c)$.
Indeed, each label graph identifies the witness with the value of its
function, and conversely $g(c)$ itself serves as witness. Applying this
fact on both sides of `pairedLabelling` gives

$$
 b\sim_{P,Q}c \quad\Longleftrightarrow\quad f(b)=g(c)
 \quad\Longleftrightarrow\quad u(jb)=v(j'c)
 \quad\Longleftrightarrow\quad jb\sim_{P,Q}j'c.
$$

`PairedLabelling.matching` also uses preservation of integrality by
$j,j'$ from `pairedLabelling`. For a match, both original integrality
tests reduce to membership of the same label in the piece at depth zero,
so the transported parameters agree in integrality. Finally, given $b$,
surjectivity of $g$ lifts $f(b)$ to a suitable $c$. Given $c$, use
surjectivity of $f$ instead. The equivalence above makes either lift a
match for both data at once.
