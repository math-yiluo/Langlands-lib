# Small moves along invariant cocharacters

`nearbyStep` proves `NearbyStepStatement` from [FacetFixed](FacetFixed.md).
This is the geometric step in the proof of Waldspurger's Lemma 2.10.2,
*Endoscopie et changement de caractéristique*, §2.10, p. 28
(`waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
`17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`).
The direction in that proof comes from a triple. Here one can take any
integral cocharacter $\mu$ invariant on the selected roots, and use the
full grid of split walls for any positive $e$.

For a rational cut $x$ changing at speed $c$, continuity gives

$$
\lceil ex\rceil-1 < e(x+\delta c) < \lfloor ex\rfloor+1
$$

for $\delta$ near zero. Every integer at most the middle term is therefore
at most $ex$, and every integer at least the middle term is at least
$ex$. Dividing by $e$ proves `CutClosure e (x + δ * c) x`, including
when $ex$ is an integer. In that case either direction of departure
from the wall is allowed.

The depth cut has speed $2$ and `rootDepth_step` gives speed
$2-\mu(\alpha)$ for each root cut. Intersecting these finitely many
neighborhoods with $\delta<\varepsilon$ leaves a neighborhood of zero.
`exists_pos_primeDen` takes $\delta=1/(pn+1)$ there for $n$ sufficiently
large, where $p$ is the residue characteristic. The denominator is prime
to $p$, so `Transport.Admissible.step` preserves admissibility. The cut
inequalities put the starting pair in the closure of the new cell.
