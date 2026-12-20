# Quadratic determinants on the auxiliary planes

For an auxiliary quadratic field `L.E` over `K`, `AuxiliaryField.determinant`
is the Hecke character obtained by composing the arithmetic Artin map with
the nontrivial sign of the Galois group. This is the quadratic character
required as the determinant of the standard pair of an orthogonal plane.
The formulas here concern the character and the candidate coordinates.
Identification with a transferred representation is a separate assertion.

## Norms and components

The sign has trivial kernel on the group of order two, so the Artin kernel
theorem gives `determinant_normKernel`. Triviality on norms in degree two
gives `determinant_sq`. The cyclic local norm kernel theorem identifies the
kernel at a finite place with the image of the unit group of **any** one
upper completion under the field norm. At a split place the scalar inclusion
is a section of that norm, so the component is trivial.

`determinant_finite` and `determinant_infinite` identify the complex values
with `Unitary.omegaFin` and `Unitary.omegaArch` for the same extension.
The finite comparison uses `nyllIdeleClassEquiv_symm_finiteClassInclusion`.
The infinite comparison checks the one-place ideles coordinate by coordinate
and uses the compatibility with one on the finite factor. For totally real
`K`, `determinant_real` gives the sign in `realChart`. Indeed the extension
is complex at every real place, so the sign is negative at minus one.
A positive element has a square root in the completion and the character
is quadratic. Multiplying by minus one covers negative elements.

## Ramification

By the unit criterion for the arithmetic Artin map, triviality on local
units is equivalent to all primes above the place being unramified. The
ramification index criterion then gives `determinant_unramified`, exactly
the complement of `L.ramified`. In `planePair` the first character is an
unramified order character, and the second is its product with this
quadratic component. By `pair_ramified`, exactly the second coordinate
ramifies at each ramified place. For a sign as the value of the order
character at a uniformizer, `planePair_det` identifies the product with
the quadratic component.

The disjointness in `CM.Family` now gives `Family.determinant_sparse` and
`Family.pairs_sparse` at every finite place. Each field has at least one
ramified prime, so `Family.determinant_injective` also separates distinct
indices by their global quadratic characters.
