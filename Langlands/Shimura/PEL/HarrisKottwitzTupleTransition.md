# Comparing the transported crystal with an integral tuple frame

`CrystalPeriod.TupleFrame.conjugator` starts with a tuple frame $B$, the
pairing identity on its own coordinates for the canonical Weil identification,
and a crystalline frame on another abelian scheme. They have the same
coefficient embedding. A rational isomorphism from the tuple has inverse
intertwining the two actions and Frobenius endomorphisms. It pulls the other
polarization back to $q$ times the tuple polarization for $q\in\mathbf Q^\times$.

The result is a similitude $g$ with $g^{-1}\delta\sigma(g)=B.\mathrm{point}$.
For every $x$, the other crystal's functional at $x$ is integral on the inverse
pullback of the tuple's Dieudonné module exactly when $xg$ belongs to the
reference lattice.

The proof combines the following comparisons.

* `CrystalFrame.asPaired` uses uniqueness of the Weil identification to put
  the given coordinates in `PairedFrame` without changing their embedding or
  functionals. `PairedFrame.pullback` transports them along the isomorphism,
  using naturality of the Weil pairing.
* `PairedFrame.fixedCoordinates` uses the one-step Frobenius identity on
  functionals, iterated through the period and followed by the descent identity,
  to land in `fixedDual`. The inverse of the frame of $B$ now gives a linear
  endomorphism of the regular module. Injectivity of the transported frame and
  finite dimensionality make this an automorphism.
* `pairedConjugator` checks compatibility with left multiplication and
  Frobenius by evaluating in the frame of $B$. The scaled pairing follows from
  `framePairing_smul` and the two pairing identities. The multiplier $q$ enters
  on the side of the tuple frame. `VirtualDatum.transitionConjugator` produces
  right multiplication by $g$ with the required twisted conjugacy.
* Substitution of the resulting equality of functionals into `TupleFrame.integral`
  gives the lattice criterion on the entire integral module.
