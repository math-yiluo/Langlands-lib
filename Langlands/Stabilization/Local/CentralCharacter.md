# Detection of central scalars at fixed infinitesimal character

The normalization in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.5.1, p. 1206, removes the action of the
split centre before twisting. For inversion in X.7.2, p. 1230, one
needs this normalization on the representations contributing to the
discrete comparison. `CentralCharacter.Statement` is a consequence of
the determination of semi-finite combinations by their traces in
X.5.3–4, pp. 1207–1213.

Fix a semi-finite combination \(d\) on an `AdelicSpectrum` and an
element \(z\) of the centre of the adelic group. Each test \(f\) has
a translate \(h\) with \(h(az)=f(a)\), and each ordinary action
\(\rho_i(z)\) is scalar. Fix an infinitesimal character \(\nu\) and
\(r\in\mathbb C\). The following conditions are equivalent.

* The twisted trace at \(\nu\) on \(h\) is \(r\) times its value on \(f\)
  for every pair of tests satisfying this translation relation.
* Every \(i\) of infinitesimal character \(\nu\) with \(d_i\ne0\)
  satisfies \(\rho_i(z)=r\,\mathrm{id}\).

In particular, translation invariance of each part suffices to test
triviality of the central action throughout the support. Fixing \(\nu\)
allows character determination without a multiplier separating the
entire spectrum.
