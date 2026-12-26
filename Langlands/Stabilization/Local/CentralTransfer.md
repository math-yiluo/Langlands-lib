# Propagation of the central normalization

`CentralTransfer.Statement` is an induction step for the central
translation in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.7.2, p. 1230. It combines the ordinary
normalization of X.5.1, p. 1206, with the subtraction and transfer on
pairs of labels in X.5.8–9, pp. 1216–1218.

Write \(P\) for the normalized discrete model realizing \(d\) and \(B\)
for the endoscopic family with the inputs of `AdelicEndoscopicFamily.Inputs`.
For a lifted height \(z\), `Compatible B z` requires that each source have
an element \(z'\) of its canonical split central subgroup with two properties.

* The ordinary actions on the support of that source's stable coefficients
  are trivial at \(z'\).
* For any match \(f,g\) at a level containing the ramified set and admitting
  the datum, the translates \(h(az)=f(a)\) and \(k(bz')=g(b)\) still match
  at that level when \(h\) has the outside unit there.

These are inputs on the smaller stable spectra and on geometric transfer.
Compatibility is required for every lifted height. The assertion uses the
ordinary shift `CentralDiscrete.Statement` and the scalar criterion
`CentralCharacter.Statement` on both sides.

The projected endoscopic trace on each label pair is unchanged on translating
tests with the outside unit at the given level. The trace at each
infinitesimal character and the whole transferred distribution are unchanged
on arbitrary translated tests. On every constituent in the union of the
supports of \(d\) and `B.coefficients`, each lifted height acts trivially.
This supplies the central action hypothesis of `CentralComparison.Statement`.
It also gives triviality on the support of the difference, including the
stable subtraction when \(B\) exhausts the proper data in X.5.8.
