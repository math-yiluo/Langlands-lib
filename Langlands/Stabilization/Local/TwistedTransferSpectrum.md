# Spectral descent for a transferred orbital class

Mœglin–Waldspurger, vol. 2, VIII.3.6, pp. 965–968, treats the
elliptic case by uniqueness of a transfer decomposition and the
induced case by summing coefficients over height fibres.
`TwistedTransferSpectrumStatement` states this implication for a
class \(q\) on a twisted Levi with height group identified with a
full lattice \(\Lambda\). It applies to the assembled endoscopic theta
class when the indicated expansions are available.

The compact orbital classes have their Haar lines and the linear
forms the dual lines. `traceSum` sums the duals of the ordinary
transfers in `LeviTransfers`. In particular it uses the same maps
on compact classes as the slice identities. There is no additional
index factor in this sum, in accord with VIII.3.6(1), p. 965.
`Good` means rapid decrease and a Fourier series extending to a
coroot-rational function, with the sign conventions of VIII.1.7,
p. 951.

* `EllipticExpansion` assumes a unique decomposition of a functional
  in a specified subspace of families, representing the invariant
  stable elliptic traces in the application. At every period of
  \(\Lambda\) there must be a decomposition in that same subspace
  with the prescribed exponential twist on the target slices.
  The target classes \(\Phi_j(y)\) agree on \(\Lambda\) with the
  transfers of the slices of \(q\). They vanish off their own
  lattices \(\Gamma_j\). Every point of \(\Gamma_j\) has a positive
  multiple in \(\Lambda\). The `Good` assumption over \(\Gamma_j\)
  corresponds to VIII.3.1(4), p. 962. The conclusion includes
  vanishing of each individual trace value outside \(\Lambda\).
* For the induced case the coefficient sequence must be a finite
  linear combination of `ProjectedTerm` sequences. Each uses a
  Levi inclusion, lattice coordinates with compatible origins and
  a linear height projection taking allowed nonzero coroot rays to
  allowed nonzero rays. A second coordinate separates points on
  each fibre and takes finitely many values on the orbital support.
  The lower class has `Good` coefficients, and its compact slices
  at projected heights are specified on orbital rows. These are the
  inputs for VIII.3.6(2)–(3), p. 967. The span allows any finite
  descent coefficients, including the \(d\)-coefficients there.

The reindexed class has both spectral properties for the span of
the functionals admitting either expansion. The statement assumes the
expansions and does not identify this span with the tempered dual.
