# Exact orders on jets of a twisted Cartan lattice

`Langlands.RootValuation.cartanJets` proves
[`CartanJetsStatement`](CartanJets.md). Fix a twisted basis `E` over an
algebraically closed field, finitely many linear forms $\alpha_i$, a positive
level $N$ and orders $m_i<\ell N$. The level counts coefficients in the base
parameter $t=u^\ell$, while each order counts powers of $u$.

## Realization at level $N$

Let $x$ be a tuple of base power series and $v_j$ the coefficient of $u^j$
in `E.expand x`. By `TwistedBasis.range_expand` this expansion is a twisted
arc, and every twisted arc has such a presentation. The evaluation part of
`CartanRankStatement` identifies the value of `E.jetForm N (α i) j` at
`truncate N x` with $\alpha_i(v_j)$ for $j<\ell N$.

The rational point criterion in `LinearCutStatement` tests the rows of
`E.equations N α m`, indexed by pairs $(i,j)$ with $j<m_i$, for vanishing.
It tests the row at $j=m_i$ for each $i$ for nonvanishing. The strict bound
on $m_i$ puts both tests in the evaluation range. Thus the truncated point
belongs to `E.sourceLocus N α m` exactly when $x$ belongs to `E.sourceArcs α m`.
This equivalence gives saturation, since any two arcs with the same truncation
pass the same tests. Local closedness also follows from `LinearCutStatement`,
which completes `Realizes` even when the stratum is empty.

## Codimension of a nonempty stratum

Present an arc in the Cartan stratum as `E.expand x`. Its truncated point
witnesses nonemptiness of the jet locus. The irreducibility and codimension
conclusions of `LinearCutStatement` now apply. For the common kernel $D$ of
the vanishing rows, the scheme codimension is $nN-\dim_k D$. The rank part
of `CartanRankStatement` gives
\[
  \dim_k D + \sum_{j<\ell N}
  \bigl(\dim_k W_j-\dim_k L_j\bigr) = nN,
\]
where $W_j$ is `weightSpace w ζ j` and $L_j$ is `lowerSpace α w ζ m j`.
Cancelling $\dim_k D$ in the natural numbers gives precisely `linearCost`
before casting to `ℕ∞`. Applying `LevelIndependenceStatement` to the
realization at the positive level $N$ transfers the same value to `arcCodim`.

## Relation to root valuations

Goresky, Kottwitz and MacPherson, *Codimensions of root valuation strata*,
arXiv math/0601197v1 (`gkm-root-valuation-strata-math-0601197v1`, PDF SHA-256
`6510e4a518d897b1e1018bc21791b3f467ecfc9b35249103c1fd9a05892e812b`),
§§4.3, 4.6 and 4.8, pp. 7–8, give the eigenspace coordinates and the
normalization $m_i=\ell r(\alpha_i)$. In that setting $W_j=\mathfrak t(w,j)$
and $L_j=W_j\cap\mathfrak a_{j+1}$. These are the spaces in the proof of
Proposition 6.0.1(4), p. 15. The sum stops at $\ell N$ because for
$j\ge\ell N$ no vanishing rows remain. The argument above gives the
admissibility, local closedness, irreducibility and codimension conclusions
of Proposition 6.0.1(1), (3) and (4), pp. 14–15, in coordinates for a finite
family of linear forms. The identification of arc and jet codimensions
implements the convention of §5.5, p. 14.
