# Rank of the linear conditions on twisted Cartan jets

`Langlands.RootValuation.cartanRank` proves `CartanRankStatement` from
`Langlands.Algebra.RootValuation.CartanJets`. Given a twisted basis `E`, a level
$N$ and bounds $m_i<\ell N$, let $K$ be the common kernel of the rows indexed
by $(i,j)$ with $j<m_i$. The rank calculation is
\[
  \dim_k K+\sum_{j<\ell N}(\dim_k W_j-\dim_k L_j)=nN,
\]
where $W_j$ is `weightSpace w ζ j` and $L_j$ is `lowerSpace α w ζ m j`.
It holds for an arbitrary family of linear forms, including an infinite family.

## Coefficients and dimensions

For $j<\ell N$, the quotient $q=\lfloor j/\ell\rfloor$ lies below $N$.
`TwistedBasis.jetForm_truncate` evaluates the row of a linear form $a$ on a
truncated arc $x$. Each basis vector $b_i$ of shift $j\bmod\ell$ contributes
$a(b_i)$ times the coefficient of degree $q$ of $x_i$. Moving $a$ through
the sum gives $a$ applied to `E.expand x j`. Truncating the zero-padded
lift of any jet recovers that jet, so `TwistedBasis.jetForm_apply` gives the
same identity on arbitrary jets.

`TwistedBasis.finrank_of_coefficients` treats a submodule $P$ of jets whose
membership condition is that the expanded coefficients below $\ell N$ belong
to prescribed subspaces $S_j\subseteq W_j$. It sends $P$ to
$\prod_{j<\ell N} S_j$ by lifting and expanding. Testing against each basis
coordinate gives linearity by `jetForm_apply`. Two jets with equal images
are equal by `TwistedBasis.truncate_eq_iff`. For surjectivity, extend any
tuple in the product by zero in higher degrees. This gives a twisted arc,
so `TwistedBasis.range_expand` supplies its power series coordinates.
Truncating those coordinates gives a jet in $P$ with the prescribed image.
The resulting linear equivalence and `Module.finrank_pi_fintype` give
$\dim_k P=\sum_{j<\ell N}\dim_k S_j$.

`TwistedBasis.finrank_equations` first takes $S_j=W_j$. All jets qualify and
the coordinate space has dimension $nN$. For $P=K$, the row identity and
`mem_lowerSpace_iff` give exactly $S_j=L_j$, since the equations in degree
$j$ are those with $j<m_i$. The bound on $m_i$ ensures each such row is
within the truncation. Since $L_j\subseteq W_j$, adding the dimension
difference in `linearCost` recovers $\dim_k W_j$ in each degree.

## Relation to the root valuation formula

Goresky, Kottwitz and MacPherson, *Codimensions of root valuation strata*,
`gkm-root-valuation-strata-math-0601197v1`
(SHA-256 `6510e4a518d897b1e1018bc21791b3f467ecfc9b35249103c1fd9a05892e812b`),
§4.3, equation (4.3.1), p. 7, and §§4.6–4.8, p. 8, describe the weight
spaces, the truncation and the change of scale $m_i=\ell r(\alpha_i)$.
In the proof of Proposition 6.0.1(2),(4), pp. 14–15, $L_j$ corresponds to
$\mathfrak t(w,j)\cap\mathfrak a_{j+1}$. The sum here computes the linear
codimension before the passage to eigenspaces of quotients. The calculation
uses only lower bounds and requires no nonemptiness assumption on the
exact-order stratum.

This is the linear calculation for the term $d(w,r)$ of Ngô,
*Le lemme fondamental pour les algèbres de Lie*,
`ngo-2010-fundamental-lemma-published`
(SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
§5.7, p. 103. The geometric assertions about the exact-order locus are
separate in `CartanJetsStatement`.
