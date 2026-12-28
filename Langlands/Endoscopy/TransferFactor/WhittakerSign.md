# The determinant sign in the Whittaker normalization

`Langlands.Endoscopy.TransferFactor.Whittaker.EpsilonSignStatement` states
the square identity of Kottwitz–Shelstad, *Foundations of twisted endoscopy*,
§5.3, p. 65, for the ordinary endoscopic virtual representation. It includes
the sign assertion in *On splitting invariants and sign conventions in endoscopic
transfer*, §5.5, p. 15.

Use the [virtual representation and local constant](WhittakerArtin.md) attached
to two pinning data over a finite intermediate extension $E$ in the algebraic
closure of a p-adic field $B$. Let $K$ be a separable closure of $E$ and pull
the Galois actions back by a continuous $q:W_E\to\operatorname{Gal}(K/E)$.
For the supplied reciprocity family, system of local constants, nontrivial
additive character $\psi$ and self-dual measure, the assertion is
$$
  \varepsilon_L(V,\psi)^2=\det(V)(-1),\qquad \det(V)(-1)\in\{1,-1\}.
$$
`fieldDeterminant` is the determinant character of the exact virtual class
transported to $E^\times$ by reciprocity. Both sides are complex units.

The identity is stated for all such continuous maps and pinning data. In the
application $q$ is the Weil map and the tori come from rational splittings.
The sign can affect the product of the two corrected factors because both
use $\varepsilon_L(V,\psi)$ in (5.5.1) and (5.5.2). This module states the
identity for the scalar alone and gives no proof.
