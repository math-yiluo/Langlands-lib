# Local orbital representatives on a real K-space

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.1.3, p. 475, a local representative \(f'\) on the Levi gives the
extension \(I_{\tilde M}^{\tilde G}(\gamma,f)=I^{\tilde M}(\gamma,f')\)
over a semisimple class. V.1.9, pp. 486–489, supplies representatives on a
real \(K\)-space for the endoscopic version. The comparison in V.1.11,
pp. 489–490, equations (1)–(4), uses the fact that the pairing on the
right depends only on regular orbital values near the class.

`KRealGermsStatement` isolates this dependence and the linear extension
it gives for *realizable* regular germs. It applies to a real `MW.KSpace`
with the analytic data `C` of `GeometricTransfer.KOrbital` and a set \(O\)
of semisimple points, in particular a stable semisimple class. The formula
also makes sense for arbitrary \(O\) since `overSemisimple` tests
semisimplicity in its definition. The space `geomOver C O` imposes both
finite rational orbit support and support over \(O\), including points
with a commuting unipotent part.

* `kRegularValues C` first takes the common Haar coordinate of a test in
  \(I(C)\otimes\mathrm{Mes}(C)\). It then evaluates the normalized
  strongly regular orbital forms in each component. In the coordinates
  of `KOrbital.eval_proj` this includes the discriminant square root
  `targetRoot` and the factor `ArchIntegrals.index` converting from the
  full centralizer to the neutral centralizer.
* `kRegularNull C O` consists of families vanishing componentwise wherever
  \(q(p)<1\) on the strongly regular set, for some nonnegative smooth
  real function \(q\) in each component. The function is constant on each
  strongly regular rational orbit and zero over the component part of
  \(O\). This is a concrete neighborhood condition using invariant
  parameters. For example a squared distance to a parameter value, divided
  by a squared positive radius, gives such a function for a smooth Euclidean
  class parameter constant over \(O\). Addition of the two functions
  refines two such neighborhoods at once.
* `kRegularGerm` takes the quotient by these null families.
  `kOrbitalGerms` is its image. In particular a family agreeing locally
  with a test yields an element of this image even if the family itself
  is only locally represented.

The statement asserts equality of `kLocalPairing` for representatives
whose difference has null regular values. Equivalently the measured
pairing descends to the realizable germs. Its unique linear descent \(T\)
satisfies
\[
 T([f\otimes n])(\delta\otimes m)=m(n)\,\delta(f),
\]
where \(n\) belongs to the common measure line and \(m\) to its dual.
The descent uses the smooth invariant cutoff property in each component
and the finite component decomposition of geometric distributions.
Existence of local representatives for specific weighted integrals and
the passage from ambient regularity to this neighborhood condition are
separate issues.
