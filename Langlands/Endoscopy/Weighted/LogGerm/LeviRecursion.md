# Recovering shifted values by descent to complementary Levis

`LogGerm.LogarithmicDescentStatement` in `Langlands.Endoscopy.Weighted`
gives a coordinate version of the calculus and finite induction needed
for the ordinary part of the weighted expansion. The source is
C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), II.1.5(3) p. 196, II.1.7 pp. 199–201,
II.3.1 pp. 276–277, II.3.2 pp. 280–282 and II.4.1(1), II.4.7(1–2)
pp. 301, 307 (`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

## Calculus

`LogErrorStatement` is a quantitative one-factor version of II.3.1(1).
A saving of exponent $r>0$ gives a saving of exponent $r/2$ after
multiplication by one of the root logarithms. Indeed on a fixed
admissible domain, $|\alpha(a)-1|>c d(a)$. The other factor
$|1+\alpha(a)^{-1}|$ in the logarithm's argument tends to $|2|>0$.
Thus the logarithm grows at most as a constant plus $|\log d(a)|$
when $d(a)>0$. Where the radius vanishes, the original error bound
forces zero. Iterating the estimate allows any finite product.

`DisjointProductStatement` concerns products of two positive logarithmic
spans. The character sets must lie in the common larger set and their
real spans must be disjoint. This allows the concatenation of two
independent families in the definition of a permitted product.
`ExpansionLinearStatement` asks for closure under zero, addition and
complex scalar multiplication, with the same operations on the
specified constants. In adding errors one can use the smaller of their
two positive exponents near one.

## Descent rows

Fix a starting Levi $M$. In `LeviDiagram`, a row $H$ has relative
roots $S_H\subseteq S$ in the character space of the split center of
$M$. Each term represents a Levi $M\subsetneq L\subseteq H$. Its
partners $R$ are for the nonzero terms in the descent formula with
coefficients $d_M^H(L,R)$. Both root sets lie in $S_H$, and $S_L$
contains a nonzero character. The explicitly required disjointness of
real spans models the direct sum condition on apartments on p. 199,
after identification with the corresponding character subspaces.

For a fixed orbital generator, let $c_H$ and $f_H(a)$ denote the
unshifted and shifted ordinary evaluations. The hypothesis of
`LeviRecursionStatement` has the form
$$c_H\simeq f_H+\sum_L b_L\sum_R d_M^H(L,R)f_R.$$
This comes from the estimate for $J$ in II.1.5(3) with the diagonal
term separated, followed by descent of the shifted induced values by
II.4.1(1). The hypothesis on $b_L$ uses the positive-length products
for $S_L$, as in the root basis formula of II.3.2. The comparison of
errors uses the same radius and admissible domains for all rows.

`LeviDiagram.approximate` sets $u_H^0=c_H$ and recursively defines
$$u_H^{n+1}=c_H-\sum_L b_L\sum_R d_M^H(L,R)u_R^n.$$
This gives a direct substitution argument for the constant term. It
avoids having to identify the individual distribution-valued coefficients
$\rho_J$ or prove their uniqueness modulo the kernel of induction.
Every partner misses at least one root of $S_H$ by disjointness and the
nonzero root in $S_L$. Thus the root count drops. The statement asserts
this strict decrease and, whenever $n\geq |S_H|$, the three conclusions

* $u_H^n-c_H$ belongs to the positive span for $S_H$,
* $f_H\simeq u_H^n$ on the common domains,
* `Expansion S d` holds for $f_H$ with constant $c_H$.

Every nonconstant correction contains a factor from $b_L$. The disjoint
product condition keeps the substituted terms in the required span.
Uniqueness of the resulting constant as a germ requires the separate
rigidity assertions. The construction assumes the indicated descent
rows and makes no assertion about realizing them for a particular group.
