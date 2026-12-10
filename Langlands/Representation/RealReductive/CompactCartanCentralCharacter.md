# The central character of a compact Cartan parameter

For a parameter \(\lambda\) on a compact Cartan and a positive system \(\Delta\), `compactCartanCentralCharacter` is the enveloping center algebra homomorphism of highest weight \(\lambda-\rho_\Delta\). The construction uses the highest-weight definition of infinitesimal character in `DiscreteSeriesParameter` and the Verma construction in `HighestWeightVerma`.

The ordered root-space basis identifies the positive complex weight spaces with the positive real root labels. A compact-part witness therefore satisfies the highest-weight conditions for the complex Cartan. The Verma central character acts by scalars on this vector. Since the vector is nonzero, its scalar agrees on each central element with the scalar prescribed by the witness. The existing compact Cartan existence theorem then gives a witness for the bundled algebra homomorphism.
