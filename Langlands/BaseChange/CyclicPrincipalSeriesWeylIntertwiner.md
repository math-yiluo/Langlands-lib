# Weyl intertwining maps in principal-series coordinates

Let \(q=b^2\) for \(b\in\mathbb C^\times\), and let \(z\) be a tuple
of nonzero inducing parameters. For a finite Weyl element \(w\),
suppose \(z_i\ne qz_j\) on each inversion \((i,j)\) of \(w\).
`exists_weylCoordinateIntertwiner` constructs a coordinate map
from parameters \(z\circ w^{-1}\) to parameters \(z\). It commutes
with the finite left simple operators and intertwines the rotation
and torus coordinate operators for those parameter tuples.
Its composition with the sign functional is multiplication by
\((-1)^{\ell(w)}\) on that functional.

The map is constructed by induction on inversion count. An adjacent
right descent \(s\) gives \(v=ws\), with one fewer inversion.
The map for \(v\) has target parameters \(z\circ s\), and all its
required inversion denominators are among those for \(w\).
Composing it with the normalized simple operator from \(z\circ s\)
to \(z\) gives the Weyl map. The covariance identities compose,
and each simple operator contributes a factor of minus one to
the sign evaluation.

Applying the map to the identity coordinate vector gives a joint
torus eigenvector with the permuted inducing parameters.
At distinct regular parameters this vector is the uniquely
normalized vector of `weylEigenbasis`.

Source. J.-L. Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires: un lemme fondamental*, V.2, localized
generators (printed p. 867), and V.4, Weyl intertwiners and sign
normalization (printed pp. 868–870).
[Original paper](https://doi.org/10.4153/CJM-1991-049-5)
