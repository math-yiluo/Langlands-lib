# Cutting off shell integrals by the inverse in a compact open subgroup

Let \(F\) be a nonarchimedean local field with order `FML.ord F`, lattices
`FML.lattice F j` (the elements of order at least \(j\)), shells `ordShell k`
(the elements of order exactly \(k\)) and an additive Haar measure \(dt\). Let
\(\psi\) be a continuous additive character of \(F\) that is trivial on the
valuation ring and nontrivial on some element of order at least \(-1\).

The rank-one intertwining operator on Whittaker functionals is computed in
Kazhdan and Patterson (*Metaplectic forms*, Section I.3, Lemma I.3.3 on printed
pp. 77–78, its proof on pp. 81–83) through an integral over \(F\) of
\(\psi(t^{-1})\) against a function \(g\). The integral
`kpSimpleWhittakerCutoffIntegral` (module
`Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleMatrix`) cuts it off to the
nonzero \(t\) whose root element `kpWhittakerSimpleRoot σ D hn i.rev t⁻¹` lies in
a compact open subgroup `K'` of the unipotent group. Since that root map is
additive (`kpWhittakerSimpleRoot_add`), in the coordinate \(x=t^{-1}\) the cutoff
is the condition \(x\in S\) for an additive subgroup \(S\) of \(F\). This file shows two
things when \(S\) contains the lattice of order \(-1\) and lies in some lattice,
and \(g\) is invariant under the principal units:

- the cutoff integral equals the integral over the elements of order at most one,
  whatever \(S\) is;
- under a scaling law for \(g\), this integral is a finite combination of shell
  integrals.

The source sums the shells directly; this file adds the comparison with the
cutoff region.

## Lattices and compact sets

`exists_ord_eq_of_ne_zero` gives the integer order of a nonzero element.
`lattice_subset_lattice` states that the lattices decrease as the order grows.
`exists_subset_lattice_of_isCompact` states that a compact subset of \(F\) lies in
some lattice `FML.lattice F (-N)`. The lattices of order \(-N\), \(N\in\mathbb N\),
form an increasing open cover of \(F\).

## Invariance and continuity on shells

`continuousOn_ordShell_of_mul_invariant`: suppose a function \(g\) on the shell of
order \(k\) satisfies \(g((1+x)t)=g(t)\) whenever \(\operatorname{ord} x\ge m\).
Then \(g\) is continuous on the shell. Indeed, near \(t\) every \(t'\) with
\(\operatorname{ord}(t'-t)\ge m+k\) has the form \((1+x)t\) with
\(x=(t'-t)t^{-1}\) of order at least \(m\), so \(g\) is constant there.

`integrableOn_ordShell_of_mul_invariant`: if \(g\) is invariant under
multiplication by \(1+x\), \(\operatorname{ord} x\ge 1\), on \(F^\times\), then
\(\psi(t^{-1})g(t)\) is continuous on every (compact) shell, hence integrable
there.

## The cutoff region

For an additive subgroup \(S\) of \(F\), `invCutoff S` is the set
\(\{t\in F: t\ne 0,\ t^{-1}\in S\}\) (`mem_invCutoff`).

`mul_one_add_mem_inv_iff`: let \(S\) be an additive subgroup containing the
lattice of order \(-1\), let \(k\ge 2\), let \(\operatorname{ord} t=k\) and let
\(\operatorname{ord} x\ge k-1\). Then \(((1+x)t)^{-1}\in S\) if and only if
\(t^{-1}\in S\). The reason is
\[
  ((1+x)t)^{-1}=t^{-1}+t^{-1}(1+x)^{-1}(-x),
\]
and the last term has order at least \(-k+0+(k-1)=-1\).

`integral_indicator_inv_mem_eq_setIntegral_ordAtMost_one` is the cutoff
statement. Let \(S\) be an additive subgroup with
\(\mathrm{lattice}(-1)\subseteq S\subseteq\mathrm{lattice}(-N)\). Let \(g\) be
invariant under multiplication by principal units on \(F^\times\), and suppose
\(\psi(t^{-1})g(t)\) is integrable on `ordAtMost 1`. Then
\[
  \int_{t\ne0,\ t^{-1}\in S}\psi(t^{-1})g(t)\,dt
  =\int_{\operatorname{ord} t\le 1}\psi(t^{-1})g(t)\,dt .
\]
The proof:

1. The cutoff region \(R=\{t\ne 0: t^{-1}\in S\}\) is measurable, since \(S\) is
   an open subgroup and inversion is measurable.
2. \(R\) contains the elements of order at most one, because their inverses lie
   in the lattice of order \(-1\).
3. \(R\) consists of elements of order at most \(\max(N,1)\).
4. On a shell of order \(k\ge 2\), the function \(1_R\,g\) is invariant under
   multiplication by \(1+x\), \(\operatorname{ord} x\ge k-1\)
   (`mul_one_add_mem_inv_iff`), hence continuous there. So the integral of
   \(\psi(t^{-1})1_R(t)g(t)\) over that shell vanishes by
   `setIntegral_ordShell_addChar_inv_eq_zero`.
5. An induction adds these shells one at a time to the elements of order at most
   one, up to order \(\max(N,1)\).

`integral_indicator_inv_mem_eq_add_geometric` combines this with the summation
theorem `integrableOn_ordAtMost_one_and_setIntegral_eq` of the module
`Langlands.Covering.KazhdanPatterson.KPTameShellSums`. Suppose moreover that
\(g(at)=\rho\,|a|^{-1}g(t)\) on the shells of nonpositive order, where
\(\operatorname{ord} a=-n<0\) and \(\|\rho\|<1\). Then
\[
  \int_{t\ne0,\ t^{-1}\in S}\psi(t^{-1})g(t)\,dt
  =\int_{\operatorname{ord} t=1}\psi(t^{-1})g(t)\,dt
   +(1-\rho)^{-1}\sum_{j=0}^{n-1}\int_{\operatorname{ord} t=-j}\psi(t^{-1})g(t)\,dt .
\]
On the shells of nonpositive order \(\psi(t^{-1})=\psi((at)^{-1})=1\), so the
integrand obeys the same scaling law as \(g\). Integrability on the shells comes
from `integrableOn_ordShell_of_mul_invariant`.
