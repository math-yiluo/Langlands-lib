# Common elliptic parameters for the pinned families

`PinnedEllipticDescentStatement` combines the two changes of variables and the coefficient comparison of J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, pp. 159–170 through (20) (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).

## Geometric data

Work over a characteristic-zero nonarchimedean local field with a finite unramified quotient. Use `EllipticRootBase` and `EllipticRootFamily` for the lifts, the root tables and the full families of Levis. This includes the placed endoscopic centralizers and the lattice equations for their roots. The real coordinates have a common Euclidean structure. `Pinnings` specifies the groups with Galois pinning and the barred derived cover. At each common index one supplies `CoverAt` with the two pinned covers and transport. `Adapted` requires the initial Levi centralizer descriptions, the first Levi and chamber, and the compatibility of the action on the initial projection in `BaseLevis`. These conditions use only the underlying charts and actions of the covers. The compatibility proofs used to express them are supplied in the conclusion.

The statement takes these geometric identifications as input. It does not construct pinnings or integral models. The calculation under these hypotheses requires no additional restriction on the residue characteristic.

## Conclusions

The result is a single `Descent` with the following data.

* `centers` identifies the fixed centres using the absolute Galois group. `geometry`, `projected`, `matching`, `N` and `spaces` describe the centralizers on the full families, including the forward and reverse operations. The projections in `projections` are surjective whenever the barred Jacobian is nonzero.
* `parameters` gives completeness and finiteness of the indices. `Common` imposes both ellipticity and both nonvanishing conditions (9)–(12). Its map to the epsilon expansion is bijective and its map to the barred expansion is onto with each fibre of cardinality the nonzero `fiberIndex` of (13). It identifies the two nonvanishing conditions with real splittings and gives equality of the two Jacobians at each common index.
* At every such index, `P` is the realized centre diagram, including the product $T_0=VU$ in (18). `coefficients` gives (16), with the barred coefficient divided by the fibre size and the twisted coefficient multiplied by the stable descent factor. For the common Jacobian $d$, (17), (19) and (20) take the form
  $$c_I=d[A:U]^{-1}C_0,\qquad c_J=d[B:U]^{-1}C_0,\qquad c_I/c_J=[A:U]^{-1}[B:U].$$
  Here $C_0$ is `commonFactor`. Inside $T_0$, $A$ uses the pullback of the **full** fixed induced barred centre and $B$ the fixed epsilon Levi centre. The connected component of the latter is $U$.
* `W` gives the transfer with the isogeny in the original root table and both prescribed actions. `lie` retains the pinned diagram. `c` gives the integral coroot data with the original charts. `inputs` provides `DescentCoefficientInputs`, in particular a `SimpleCorootMatching`, an injection of the sum of the two character lattices into the projected coroot space taking each summand to its prescribed image, and the annihilator identifications. Under evaluation the first annihilator gives $B$, the second gives $A$, and their common finite-index subgroup maps to $U$.

The assertion ends at (20), before the inverse correction and comparison of Lie values.
