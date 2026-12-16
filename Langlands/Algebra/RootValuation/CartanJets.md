# The finite jet locus of a twisted Cartan stratum

This is the coordinate form of the admissibility and codimension calculation
in Goresky, Kottwitz and MacPherson, *Codimensions of root valuation strata*,
§§4.3 and 4.6 (pp. 7–8) and Proposition 6.0.1 (pp. 14–15 of the supplied
preprint). The codimension here is the term $d(w,r)$ in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §5.7, p. 103. This module gives
statements for a family of linear forms $\alpha_i$. In the root application
$m_i=\ell r(i)$ measures order in the tame parameter $u$, with $t=u^\ell$.

## Equations on jets

Fix `E : TwistedBasis w ζ ℓ n`, with basis vectors $b_q$ of shifts $s_q$.
For a length $N$ jet $z$, a linear form $a$, and $j<\ell N$,
`E.jetForm N a j` is the linear form
\[
  z\longmapsto \sum_{s_q=j\bmod\ell} a(b_q)z_{q,\lfloor j/\ell\rfloor}.
\]
The definition gives zero above this range. `E.equations N α m` consists of
the rows for $a=\alpha_i$ and $j<m_i$. `E.sourceLocus N α m` uses `linearCut`
to impose those equations and nonvanishing of the rows at $j=m_i$.
`E.sourceArcs α m` is the inverse image of `cartanStratum` under expansion
in the basis `E`.

## Statements

`CartanRankStatement` identifies each row below $\ell N$ on a truncated
arc with the corresponding coefficient after expansion and application
of $a$. If $m_i<\ell N$ for all $i$, the common kernel of the equations has
dimension $nN$ minus `linearCost α w ζ m (ℓ * N)`. The reason for the sum
in `linearCost` is that the coefficient spaces in the tame parameter are
independent. In degree $j$ the equations restrict `weightSpace w ζ j` to
`lowerSpace α w ζ m j`.

`CartanJetsStatement` takes $k$ algebraically closed, finitely many forms,
a positive level $N$ and $m_i<\ell N$ for all $i$. It states that the
locally closed scheme locus realizes the cylinder of arcs in the sense of
`Langlands.AffineJet.Realizes`. If the Cartan stratum is nonempty, the locus
is irreducible and its scheme codimension and the arc codimension are both
`linearCost α w ζ m (ℓ * N)`. The nonvanishing conditions select a nonempty
open subset of the linear space in this case. These are the statements for
the source of the toral quotient map.
