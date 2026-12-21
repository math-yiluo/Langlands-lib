# From orbital identities to lifts by matched pairs

Hiraga, *On functoriality of Zelevinski involutions*, Theorem 5.6,
pp. 1641–1642, compares characters at large powers of a central element
and regroups the terms by Weyl classes. In the [ordered Jacquet
criterion](OrderedJacquet.md) the spectral input concerns one pair of
connected tests at a time. `OrderedLiftingStatement` separates the
additional linear algebra needed for that convention from orbital and
character identities. It consists of the following three assertions.

## Choosing tests at a Levi

`LeviMatches` says that for every ambient parabolic $p$, Weyl label $z$
and supported Levi test $h$ there exists a matching product test $k$ at
that Levi. This is equivalent to `SmoothTransfer`, which asks for a linear
choice defined on the full ambient Levi test space and required to match
on supported tests only. Matching is a system of linear equalities, so a
choice on a basis of the supported subspace can be extended linearly.

## Splitting a match at the group

`connectedProducts` is the span of the actual tensors of pairs of
connected tests transported to the chosen keys. `InImage` means that a
product test has a matching ambient test on the prescribed component,
using [the orbital rows](OrderedLevi.md). `PureImage` says that each member
of `connectedProducts` in this image lies in the span of the single tensors
in the image. It is equivalent to `SplitMatches`. For every such product
test $k$ and **every** supported match $f$, the latter requires a finite
presentation
$$ f=\sum_j f_j,\qquad k=\sum_j t_{j,+}\otimes t_{j,-} $$
where each $f_j$ is supported and matches the displayed tensor. To retain
$f$ one can absorb scalars into the positive tests and pair the remainder
on the ambient side with a zero tensor.

The spanning property is a condition on actual tests. A decomposition
into tensors alone gives no matches for the individual summands. In
particular the [simultaneous image](../SimultaneousTransfer.md) in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.11, pp. 95–96, is a condition on families of orbital classes.
An application starting there still has to verify the spanning property.

## Lifting the tests

Fix $p$. `TestLifts` supplies functions $F_n(h)$ on the ambient group and
$T_{zn}(k)$ on the product group, central elements $b,d_z$ on the respective
Levis, scalars $\chi_z\in\mathbb C^\times$ and finitely supported
coefficients $c_{zn\delta}(\gamma)$ on the Levi rows. Neither lift is
required to be linear. Write $O_\delta,S_\delta$ for the source and target
orbital distributions and use subscripts $z,\gamma$ on the Levis.

* `Orbital` requires, for each supported $h$ and all sufficiently large
  $n$, that $F_n(h)$ be supported and
  $$ O_\delta(F_n(h))=\sum_z\sum_\gamma c_{zn\delta}(\gamma)O_{z,\gamma}(h) $$
  for every $\delta$. For each $z,k$ and all sufficiently large $n$,
  $T_{zn}(k)$ must belong to `connectedProducts` and satisfy
  $$ S_\delta(T_{zn}(k))=\sum_\gamma c_{zn\delta}(\gamma)S_{z,\gamma}(k) $$
  for every $\delta$.
* `Character` compares each lift with a Jacquet trace. For each irreducible
  label $\pi$ the trace of $F_n(h)$ equals the normalized Jacquet trace on
  $L_{b^n}h$. For each ordered pair of labels the product distribution on
  $T_{zn}(k)$ equals $\chi_z^n$ times the product Jacquet distribution on
  $L_{d_z^n}k$. Here $L_a h(m)=h(a^{-1}m)$, and the bounds on $n$ may depend
  on the labels and tests. The ambient comparison requires supported $h$.

If `SplitMatches` holds and such lifts with both properties exist for each
$p$, the assertion is `OrderedCuts.Lifts`. Indeed, for $k_z$ matching $h$
the orbital formulas pair $F_n(h)$ with $\sum_z T_{zn}(k_z)$ for large
$n$. Splitting this match is independent of the characters. Finiteness of
the label supports and Weyl sets then allows the character comparisons to
be used for virtual characters. Existence of the two lift functions with
the stated properties is a separate geometric and analytic hypothesis.
