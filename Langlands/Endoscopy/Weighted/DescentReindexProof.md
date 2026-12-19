# Reindexing the two weighted descent sums: the proof

`Langlands.Endoscopy.Weighted.descentReindex` proves
[`DescentReindexStatement`](DescentReindex.md), the finite change of
indices from (13) to (16) in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §§6.2–6.3. Both expansions hold for arbitrary complex
values \(s_I, s_J\); the proof uses only finite summation and casts. It
needs no inclusion of subgroups and no finiteness of an index.

## Two summation lemmas

The module has two private lemmas about complex-valued sums over finite
types.

* `sum_subtype_of_ne`: if \(g(a)\ne0\) implies \(c(a)\), then the sum of
  \(g\) over the subtype \(\{a\mid c(a)\}\) equals the sum over all
  \(a\). The proof passes to `univ.filter c` by `Finset.sum_subtype` and
  removes the filter by `Finset.sum_filter_of_ne`.
* `sum_comp_of_card_fibre`: for \(e\colon C\to S\) between finite types
  and functions \(F,G\) on \(S\) with
  \(\#\{x\mid e(x)=y\}\cdot F(y)=G(y)\) for every \(y\),
  \[
   \sum_{x\in C}F(e(x))=\sum_{y\in S}G(y).
  \]
  The proof splits the left side into fibres with
  `Fintype.sum_fiberwise'`; on the fibre over \(y\) the summand is the
  constant \(F(y)\), so the fibre contributes \(\#e^{-1}(y)\,F(y)\).

## The barred sum

Write \(P_L=\{p\mid d_I(L)\ne0\}\) for the fibre of the target of
\(e_I\) over the Levi \(L\); it is all of the elliptic lifts of \(B_L\)
when \(d_I(L)\ne0\) and empty otherwise. For a point \(y=(L,p)\) of the
target, surjectivity of \(e_I\) gives a point in the fibre over \(y\),
so the fibre size \(n(L)\) supplied by the hypothesis is positive.
Hence
\[
 n(L)\cdot\frac{d_I(L)\,i_{B_L}(p)}{n(L)}\,s_I(L,p)
 = d_I(L)\,\bigl(i_{B_L}(p)\,s_I(L,p)\bigr),
\]
in \(\mathbb C\): `push_cast` moves the casts of the real expression
inward, identifying the two casts of the rational coefficient \(i_{B_L}(p)\),
and `field_simp` cancels \(n(L)\). By `sum_comp_of_card_fibre` the sum
over \(C\) equals the sum of the right side over the target. The sigma
type splits by `Fintype.sum_sigma` into a sum over \(L\) of sums over
\(P_L\). For each \(L\), after `Finset.mul_sum`, `sum_subtype_of_ne`
replaces the sum over \(P_L\) by the sum over all elliptic lifts of
\(B_L\): a nonzero term forces \(d_I(L)\ne0\). The result is
\(\sum_L d_I(L)\sum_p i_{B_L}(p)s_I(L,p)\), which is
`barredDescentSum` after unfolding `endoscopicRegularSum`.

## The epsilon sum

Since \(e_J\) is bijective, `Function.Bijective.sum_comp` turns the sum
over \(C\) into the sum over the target
\(\Sigma_q\{L\in\epsilon(q)\mid d_J(q,L)\ne0\}\), which
`Fintype.sum_sigma` splits into a sum over the elliptic lifts \(q\) of
\(D\). For a fixed \(q\), a term with \(d_J(q,L)=0\) vanishes because
`stableDescentCoeff` is then \(0\) divided by the relative index, which
is \(0\) whatever the index is. So `sum_subtype_of_ne` extends the inner
sum to all of \(\epsilon(q)\). After `Finset.mul_sum` the two sides agree
term by term: the real product \(i_D(q)\,e(q,L)\) cast into
\(\mathbb C\) is the product of the casts, by `push_cast` and `ring`.
This is `epsilonDescentSum` after unfolding `endoscopicRegularSum`.

## Sources

* `waldspurger-2009-twisted-weighted-fl`: J.-L. Waldspurger,
  *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009),
  103–174; §6.2 (p. 158, the sums \(I\) and \(J\)) and §6.3
  (pp. 163–164, (13)–(16)); the stable coefficient follows §5.6, p. 157.
  These are the locators of [`DescentReindex.md`](DescentReindex.md);
  the proof above is a finite computation and does not follow the
  source's argument line by line.
