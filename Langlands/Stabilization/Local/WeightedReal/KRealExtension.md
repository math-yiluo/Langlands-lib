# From regular values to a geometric functional on a real K-space

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.3, p. 475, defines the geometric value over a
semisimple class by evaluating a local representative. V.1.9,
pp. 486–489, gives the corresponding local property for the endoscopic
expression. In V.1.11, pp. 489–490, equations (1)–(4) compare these two
representatives for a fixed ambient test. In the notation of p. 490 the
two expressions on nearby regular \(\tau\) are \(I^{K\tilde M}(\tau,f'')\)
and \(I^{K\tilde M}(\tau,f')\). The same respective formulas hold for
every geometric \(\gamma\) over the class.

`KRealExtensionStatement` isolates the extension and uniqueness argument
for locally represented values. Let \(O_j\) be a family of subsets of
the real K-space, intended to be the stable semisimple classes under
consideration. Write \(D_j=\mathrm{geomOver}(C,O_j)\),
\(D=\sum_j D_j\), and \(L=\mathrm{Mes}(C)\) for the common Haar line.
The map \(\iota_j\) is inclusion on distributions tensored with the
identity of \(L^*\).

* `kLocalValues` consists of functions \(v\) of the component and
  strongly regular index such that, for each \(j\), a measured invariant
  test \(f_j\) satisfies
  \[
    v-\mathrm{kRegularValues}(C,f_j)\in
       \mathrm{kRegularNull}(C,O_j).
  \]
  The null space uses smooth invariant neighborhoods as specified in
  `KRealGerms`. This formulation allows independent representatives
  for different classes.
* `kRepresents` requires such representatives with
  \(F(\iota_j d)=\mathrm{kLocalPairing}(C,O_j,d,f_j)\) for every
  \(d\in D_j\otimes L^*\). Thus for \(d=\delta\otimes m\) and
  \(f_j=h\otimes n\) the right side is \(m(n)\delta(h)\). Regular
  evaluations use the neutral centralizer normalization of
  `KOrbital.eval_proj`, including the index relative to the full centralizer.
* `kRegularCover` requires each selected index \(p\in R\) to lie over
  a member equal to its stable semisimple class, and every family
  vanishing on \(R\) to be null near every \(O_j\). The latter holds,
  for instance, if \(R\) contains the regular indices in one such
  neighborhood of each class.

Under this covering condition the regular span belongs to \(D\).
Two represented functionals agreeing on that span with every dual Haar
factor agree on \(D\otimes L^*\). Separately, if the inverse images of
the \(O_j\) under semisimple part are closed and pairwise disjoint in
each component, there is a unique linear extension from `kLocalValues`
to the algebraic dual of \(D\otimes L^*\) satisfying `kRepresents`.

The statement concerns the invariant quotient on the Levi side of the
comparison. Applying it to V.1.11 also requires the weighted operations,
their local representatives, and verification of the covering condition
for the ambient regular set.
