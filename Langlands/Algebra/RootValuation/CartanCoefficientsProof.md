# Coefficient tests and the cost of positive root orders

`Langlands.RootValuation.cartanCoefficients` proves
`CartanCoefficientsStatement` from [Coefficients](Coefficients.md). The field,
linear automorphism, scalar and family of linear forms are arbitrary. The
index type may be infinite or empty. Only the strict cost bound uses finite
dimensionality of the ambient space $V$.

## Orders and truncation

Write $W_j$ for `weightSpace w ζ j` and $D_j$ for `lowerSpace α w ζ m j`.
By expanding membership in the intersection of kernels, `mem_lowerSpace_iff`
gives

$$x\in D_j \iff x\in W_j \quad\text{and}\quad
  \forall i,\ j<m_i\implies \alpha_i(x)=0.$$

For a sequence $u$, `mem_cartanStratum_iff` groups these vanishing tests by
degree $j$ and keeps the separate tests $\alpha_i(u_{m_i})\ne 0$. Reading
the same conditions by index $i$ recovers all the exact orders, while
$u_j\in W_j$ for every $j$ recovers membership in `twistedArcs`.

For two twisted arcs, `cartanStratum_congr` uses agreement below $L$ first
at each $j<m_i$ and then at $m_i$ itself. The strict bound $m_i<L$ puts
both tests in range. For `linearCost_stable` the weaker bound $m_i\le L$
suffices. At every new degree $L\le j<L'$ there are no kernel conditions,
so $D_j=W_j$. `Finset.sum_subset` removes the resulting zero summands.

## The degree-zero term

In `one_le_conductor_add_linearCost`, choose an arc $u$ in the stratum
and an index with $m_i>0$. Then $D_0\subseteq\ker\alpha_i$, whereas
$\alpha_i(u_{m_i})\ne 0$. Thus $D_0$ is a proper subspace of $V$, and
`Submodule.finrank_lt` gives $\dim D_0<\dim V$. The witness $u_{m_i}$
need only belong to $V$.

Since $\zeta^0=1$, $W_0$ is the fixed space used by `conductor`. The
cutoff is positive because $0<m_i<L$. Hence `Finset.single_le_sum` bounds
$\dim W_0-\dim D_0$ by the whole linear cost. Adding the conductor
$\dim V-\dim W_0$ gives at least $\dim V-\dim D_0\ge 1$. Lean finishes
this inequality with `omega` on natural numbers.

## Source comparison

Goresky, Kottwitz and MacPherson, *Codimensions of root valuation strata*,
`gkm-root-valuation-strata-math-0601197v1`
(SHA-256 `6510e4a518d897b1e1018bc21791b3f467ecfc9b35249103c1fd9a05892e812b`),
§§4.2–4.3 and 4.8, pp. 6–9, especially Lemma 4.8.1, use
$m_i=r_E(\alpha_i)=\ell r(\alpha_i)$ and $W_j=\mathfrak t(w,j)$.
Then $D_j=W_j\cap\mathfrak a_{j+1}$, and the tests at $m_i=j$ impose
the open conditions in $\mathfrak a_{j+1}^{\sharp}$. Proposition 6.0.1(1)
and the proof of (4), pp. 14–15, give the truncation argument at
$L=\ell N$ and the sum of the dimensions of $W_j/D_j$ in this setting.
The Lean proof uses the coefficient conditions directly and derives the
strict bound by linear algebra. It makes no geometric codimension claim.
