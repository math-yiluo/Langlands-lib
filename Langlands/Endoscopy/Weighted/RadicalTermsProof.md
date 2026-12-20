# From the radical substitution to the generic limit

`Unramified.radicalTermsStatement` proves the three assertions of
[`RadicalTermsStatement`](RadicalTerms.md). The input for a single term
includes a splitting of the adjoint action, a measure-preserving chart,
and formulas for the test and weight. The argument uses these formulas
only where the hypotheses give them.

## Determinants

Write $r_i(b)$ for the characters of the inverse action $T_b$ on the
radical, with the multiplicities of the given basis. In `radicalRoots`,
the diagonal matrices give
$$
\det T_b=\prod_i r_i(b),\qquad \det(1-T_b)=\prod_i(1-r_i(b)).
$$
The first product is continuous and equals one at the identity. The sphere
of radius one around zero is open in the residue-normalized ultrametric,
so the absolute value of this product and of its inverse is one near the
identity. On `positions F S`, every $r_i(b)$ differs from one. This also
covers a character whose negative belongs to $S$, since negation in the
character lattice gives inversion on values. Thus the second determinant
is nonzero. This part works in either characteristic.

## Integrability and change of variables

Assume characteristic zero. `RadicalOrbit.term_integrable_eq` gives both
successive integrability and the normalized formula for all sufficiently
nearby parameters in general position. Write $K$ for the compact set of
the chart, $p_b$ for the split coordinates selected by $j$, and
$$
g_b(y,z)=\varphi(z)u(b,y,z)\,\mathrm{logWeight}
  \bigl(\mathrm{absolute},(\mathrm{norms}(p_b,\omega,z))_\omega\bigr).
$$

First, `compact_integrability` applies the estimate in
[`logCharts`](LogChartsProof.md) to the original density $\varphi$.
The parameter map $b\mapsto p_b$ is continuous, so the nonvanishing
hypothesis gives integrability on $K$ near one before inserting $u$.
Local constancy at $(1,y,z)$ and compactness of $Y\times K$ give a single
neighborhood of one on which $u(b,y,z)=u(1,y,z)$ throughout that product.
For each $y$ this is a bounded continuous multiplier on $K$. Moreover,
for fixed $y$ compactness of $K$ gives a neighborhood of $y$ on which
$u(1,y',z)=u(1,y,z)$ for every $z\in K$. Thus $y\mapsto\int_K g_b(y,z)\,d\mu(z)$
is locally constant and integrable for the finite measure on the compact
space $Y$.

Now fix such a $b$ in general position. Put $k=|\det(1-T_b)|_F>0$ and
$m_x=a(b)\xi(x)$. For almost every $x$, compatibility gives the inverse
unipotent action $U$ of $\xi(x)$, commuting with $T_b$. By `det_one_sub_mul`
in [RadicalNormalizationReduction](RadicalNormalizationReduction.md),
$\det(1-UT_b)=\det(1-T_b)$. Applying
[`radicalChangeStatement`](RadicalChangeProof.md) to $1-UT_b$ gives
$$
c_x(n)=m_x^{-1}n^{-1}m_xn,\qquad (c_x)_*du=k^{-1}du.
$$
Each $c_x$ is measurable. Consequently the almost everywhere identity
for the test in the new variable pulls back along $c_x$. The group identity
$n^{-1}m_x n=m_xc_x(n)$ then gives, for each $y$ and almost every $x$, the
following formula for the original test times weight, almost everywhere in $n$.
$$
f_b(y,x,n)=(1_K g_b(y,\cdot))(\theta(x,c_x(n))).
$$
On $K$ this uses the assumed formula for the weight. Off $K$ the test
vanishes, so no identity for the weight is needed there.

`substitute_integrals` pulls $1_K g_b(y,\cdot)$ back along $\theta$ to an
integrable function of $(x,v)$ for $dx\otimes du$. Fubini gives integrable
sections in $v$ for almost every $x$ and an integrable function of $x$
after this integration. Applying `integral_of_map_eq_smul` in each such
section proves integrability in the original $n$ variable and multiplies
the section integral by $k^{-1}$. The scalar is independent of $x$ and $y$.
The resulting integral is integrable in $x$ and satisfies
$$
\int_X\int_N f_b(y,x,n)\,du(n)\,dx
   = k^{-1}\int_K g_b(y,z)\,d\mu(z).
$$
Here `integral_map` uses exactly $\theta_*(dx\otimes du)=\mu$. Injectivity
of $\theta$ is unnecessary. The right side is integrable in $y$ by the
compact argument above. This proves all three integrability assertions
in the order of `RadicalOrbit.term`, using joint integrability only in
the new variables $(x,v)$.

Finally `twistedDiscriminantFactor_opposite` evaluates the normalizing
factor as $|\det T_b^{-1}|_F^{1/2} k$. The first factor is one by
`radicalRoots`. Cancelling $k$ leaves precisely the compact integral of
$g_b$ over $K$ and $Y$. In `radicalCompact` the same chart and degree
therefore witness membership of the resulting function in `compactTerms`.

## The value of the limit

`radicalLimit` uses induction on the complex span, preserving equality
on the filter of general position near one through addition and scalar
multiplication. If $f$ is generically represented by the radical span,
there is thus a compact representative $g$ of the same degree bound.
It witnesses `CompactValue S f (g 1)`. The theorem
[`compactValue_of`](UnitRealizationReduction.md), applied with
[`compactTermsReduction` and `splitRadius`](LocalDeformationReduction.md)
and the chart estimate, gives convergence to $g(1)$. The filter is
nontrivial since otherwise the constant one would agree generically with
zero in the positive span, contradicting `SeparatesConstants`. Uniqueness
identifies `limUnder` with $g(1)$ and transports the compact value and
convergence assertions to this limit. The argument never uses $f(1)$.
