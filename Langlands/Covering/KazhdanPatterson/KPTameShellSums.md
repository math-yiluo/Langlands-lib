# Sums of shell integrals over the elements of bounded order

Let \(F\) be a nonarchimedean local field with order `FML.ord F`, normalized
absolute value \(|\cdot|\) (`BaseChange.residueAbsoluteNNReal F`) and an additive
Haar measure \(dt\). The shells `ordShell k` (elements of order exactly \(k\)) and
the lattices `FML.lattice F j` come from the module
`Langlands.Covering.KazhdanPatterson.KPTameShellIntegrals`. This file
decomposes an integral over the elements of order at most one into shell
integrals, and sums the shells of nonpositive order as a geometric series. It
uses a scaling law \(f(at)=\rho\,|a|^{-1}f(t)\) by an element \(a\) of negative
order \(-n\).

This is the summation step in the computation of the rank-one intertwining
operator on Whittaker functionals by Kazhdan and Patterson (*Metaplectic forms*,
Section I.3, Lemma I.3.3 on printed pp. 77–78, its proof on pp. 81–83). There
the shells of order at least two contribute nothing. The integrand on the shells
of nonpositive order is a matrix coefficient of the covered diagonal element
attached to \(t\). Replacing \(t\) by \(\varpi^{-n}t\) multiplies this
coefficient by a fixed scalar, because \(\varpi^{n}\) gives a central element of
the covered torus. The shells of order \(\le 0\) therefore fall into \(n\)
classes modulo \(n\), and each class sums to a geometric series. The statements
here are about general complex-valued functions; the representation-theoretic
input appears only through the scaling hypothesis.

## Elements of order at most `N`

`ordAtMost N` is the set of \(t\in F\) with \(\operatorname{ord} t\le N\). Since
\(\operatorname{ord} 0=\infty\), its elements are nonzero. It is the complement
of the lattice `FML.lattice F (N + 1)`, so it is measurable for a Borel structure
(`measurableSet_ordAtMost`).

## Change of variables on shells

`mul_mem_ordShell_iff` states that if \(\operatorname{ord} a=e\), then \(at\) has
order \(e+k\) exactly when \(t\) has order \(k\).

`setIntegral_eq_mul_left` is the multiplicative change of variables for an
additive Haar measure \(\mu\) and \(a\ne 0\):
\[
  \int_s g\,d\mu=|a|\int_{a^{-1}s} g(at)\,d\mu(t),
\]
for functions with values in a real normed space. It follows from the scaling
\(a_*\mu=|a|^{-1}\mu\) (`BaseChange.map_mul_residueAbsolute`).

`setIntegral_ordShell_mul_left` applies this to shells. If
\(\operatorname{ord} a=e\) and \(f(at)=c\,f(t)\) for \(t\) of order \(k\), with a
real scalar \(c\), then
\[
  \int_{\operatorname{ord} t=e+k} f=|a|\,c\int_{\operatorname{ord} t=k} f .
\]
`setIntegral_ordShell_mul_left_complex` is the same statement for complex-valued
\(f\) and a complex scalar \(c\).

## Indexing the shells of nonpositive order

For \(n\in\mathbb N\), `shellIndex n (j, m)` is the integer \(-(j+mn)\) for
\(j<n\) and \(m\in\mathbb N\). It is nonpositive (`shellIndex_nonpos`) and
injective in \((j,m)\) (`shellIndex_injective`, uniqueness of division with
remainder). For \(n>0\) every \(k\le 0\) has this form (`exists_shellIndex_eq`),
with \(j\) and \(m\) the remainder and quotient of \(-k\) by \(n\).

Shells of different orders are disjoint (`disjoint_ordShell`). `ordAtMost_one_eq`
writes the elements of order at most one as the shell of order one together with
the union of the shells of order `shellIndex n p` over \(p\in\{0,\dots,n-1\}\times\mathbb N\).

## The geometric series

The rest of the file fixes an additive Haar measure, \(n\in\mathbb N\), an element
\(a\ne0\) with \(\operatorname{ord} a=-n\), a complex number \(\rho\) and
\(f:F\to\mathbb C\) with
\[
  f(at)=\rho\,|a|^{-1}f(t)\qquad(\operatorname{ord} t\le 0).
\]

`setIntegral_ordShell_shellIndex` states
\[
  \int_{\operatorname{ord} t=-(j+mn)} f=\rho^{m}\int_{\operatorname{ord} t=-j} f .
\]
The proof is by induction on \(m\): shell scaling with \(e=-n\) contributes the
factor \(|a|\cdot\rho\,|a|^{-1}=\rho\).
`setIntegral_norm_ordShell_shellIndex` is the same identity for \(\|f\|\) and
\(\|\rho\|\), since \(\|f(at)\|=\|\rho\|\,|a|^{-1}\|f(t)\|\).

`integrableOn_ordAtMost_one_and_setIntegral_eq` is the main statement. Suppose
\(n>0\), \(\|\rho\|<1\), and \(f\) is integrable on every shell. Then \(f\) is
integrable on the elements of order at most one, and
\[
  \int_{\operatorname{ord} t\le 1} f
  =\int_{\operatorname{ord} t=1} f+(1-\rho)^{-1}\sum_{j=0}^{n-1}
    \int_{\operatorname{ord} t=-j} f .
\]
The proof runs as follows.

1. The norm integrals over the shells `shellIndex n (j, m)` are
   \(N_j\|\rho\|^m\), where \(N_j\) is the integral of \(\|f\|\) over the shell of
   order \(-j\). These form a summable family on
   \(\{0,\dots,n-1\}\times\mathbb N\): a finite family times a geometric series
   (`Summable.mul_of_nonneg`).
2. Summability gives integrability on the union of these shells
   (`integrableOn_iUnion_of_summable_integral_norm`).
3. Countable additivity (`integral_iUnion`) turns the integral over the union
   into \(\sum_{(j,m)}\rho^m I_j\), where \(I_j\) is the integral of \(f\) over
   the shell of order \(-j\).
4. This double series is the product of the finite sum \(\sum_j I_j\) and the
   geometric series \(\sum_m\rho^m=(1-\rho)^{-1}\)
   (`tsum_mul_tsum_of_summable_norm`, `tsum_geometric_of_norm_lt_one`).
5. The shell of order one is added by `setIntegral_union`; it is disjoint from
   the shells of nonpositive order.
