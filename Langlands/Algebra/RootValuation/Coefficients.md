# Coefficients of twisted Cartan arcs

The reference for the local model is Goresky, Kottwitz and MacPherson,
*Codimensions of root valuation strata*, `gkm-root-valuation-strata-math-0601197v1`
(SHA-256 `6510e4a518d897b1e1018bc21791b3f467ecfc9b35249103c1fd9a05892e812b`),
§§4.1–4.3 and 4.6–4.8, pp. 6–9, Proposition 6.0.1 and its proof,
pp. 14–15, §8.1 and Theorem 8.2.2, pp. 17–19. The application is
Ngô, *Le lemme fondamental pour les algèbres de Lie*,
`ngo-2010-fundamental-lemma-published`
(SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
§5.7, pp. 102–104, especially Proposition 5.7.1 and the levels used in
Proposition 5.7.2.

## Coefficients and truncation

In the geometric application let $V$ be the split Cartan over the algebraically
closed residue field $k$, let $w$ have order $\ell$ prime to the characteristic,
and take $u^\ell=t$ with the chosen tame generator acting by $u\mapsto\zeta u$
for a primitive $\ell$th root $\zeta$. We use $w$ also for its action on $V$.
A series $\sum_j v_j u^j$ belongs to `twistedArcs` precisely when
$\zeta^j w v_j=v_j$ in each degree. The solutions form `weightSpace w ζ j`.
Thus `conductor` is the rank defect at degree zero. The coefficients are
ordinary sequences with values in $V$.

For root differentials $\alpha_i$, `cartanStratum` prescribes the first
nonzero coefficient of $\alpha_i(v)$ at degree $m_i$. These integers are
GKM's $r_E(\alpha_i)=\ell r(\alpha_i)$ from §4.8. In particular this uses
regularity on the generic fibre and allows a singular reduction. The subspace
`lowerSpace` in degree $j$ imposes vanishing for just those $i$ with $j<m_i$
inside the weight space. `linearCost` sums the differences of their dimensions
for $0\le j<L$. For $L$ greater than all $m_i$, this is the finite expression
for the sum on p. 15. In the source model, level $N$ in $t$ uses $L=\ell N$
coefficients in $u$.

`CartanCoefficientsStatement` states the coefficient criterion of Lemma 4.8.1,
invariance of membership under changing coefficients from $L$ on within the
twisted space, stability of the sum with respect to larger cutoffs, and a
positivity assertion. For a nonempty stratum with at least one positive order,
the conductor plus the sum is at least one. Indeed, if the conductor vanishes,
all of $V$ is fixed. A positive order forces a kernel condition in degree zero,
and its leading coefficient witnesses that the form is nonzero. These linear
claims make sense for any field, linear automorphism, scalar and family of
linear forms, even without a Weyl group, primitivity or a finite index set.

## Uniformity for bounded defect

`BoundedLabelsStatement` uses a finite group $W$ acting linearly, finitely many
indices and a bound $B$ on the local defect. `boundedLabels` keeps all pairs
$(w,m)$ satisfying

$$\sum_i m_i=\operatorname{ord}(w)(2\delta+c_w),\qquad 0\le\delta\le B$$

for some $\delta$. This is a numerical superset of the occurring labels before
passage to Weyl orbits. It comes from Ngô's local dimension identity and the
sum of root valuations. The statement asserts finiteness and the two bounds
$2(\delta+c_w)<N$ and $m_i<\operatorname{ord}(w)N$ at
`uniformLevel` $N=2(B+\dim V)+1$. Indeed $c_w\le\dim V$ and each order is
bounded by the sum. This gives the strict cutoff of GKM Theorem 8.2.2 since
its $e=(\sum_i r_i+c_w)/2$ equals $\delta+c_w$. The theorem's $\delta_r$
denotes the sum of the root valuations, distinct from Ngô's $\delta$.

Finally, for positive $\delta$ and nonempty `cartanStratum`, the statement
bounds `linearCost` plus $\delta+c_w$ below by $\delta+1$. Some order is
positive by the displayed identity. The statements here concern the linear
conditions and numerical bounds. They do not assert the geometric identification
of the sum with source codimension, the Jacobian formula, admissibility of the
image, or the local dimension identity. This module supplies no Lean proofs.
