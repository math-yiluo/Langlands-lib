# The cyclic norm on the field factors of `M_L[γ_L]`

This module proves the fourth clause of `UnramifiedSimilitudeRegularClassDescription`,
`exists_upperFieldFactors`. Let `γ` be a regular semisimple base similitude and `γ_L` its
base change. The algebra `M_L[γ_L]` has field coordinates `E` that satisfy both
`AdjointNormsOnFactors (baseChange γ) E` and `CyclicNormOnRegularFactors γ E`. In these
coordinates the cyclic generator acts through an action on the factors, and the ordered norm
`b θ(b) ⋯ θ^{d-1}(b)` of a unit of `M_L[γ_L]` is computed factorwise as the product of the
translates.

## Generic lemmas

- `orderedNorm_eq_prod`: in a commutative group, the ordered norm `orderedNorm σ d x` is
  `∏_{i<d} σ^i(x)`.
- `units_mapEquiv_pow_val`, `orderedNorm_units_val`: for the automorphism of `Aˣ` induced by a
  ring automorphism `σ` of a commutative ring `A`, the iterates and the ordered norm are
  computed on values by iterating `σ`.
- `RegularFieldFactors.ofArtinian_symm_prod_iterate`: in the residue-field coordinates of a
  reduced Artinian ring, the product of the translates `∏_{j<d} σ^j(x)` is computed factorwise
  through the iterates of `factorAction σ`.

## Restriction of the generator

- `ringEquiv_mem_regularAlgebra`, `restrictRegular`, `restrictRegular_val`: a ring
  automorphism of the product of matrix rings that fixes the matrix of a regular semisimple
  `γ` preserves its commutant. By `inRegularAlgebra_iff`, this commutant is `M[γ]`, so the
  automorphism restricts to a ring automorphism of `M[γ]`.
- `matrixAction_baseChange`: the generator `matrixAction` fixes the matrix of `γ_L`, because the
  base change is fixed by the cyclic action (`action_baseChange`).
- `cyclicNormOnRegularFactors_ofArtinian`: with `E = RegularFieldFactors.ofArtinian` and
  `factorAction` of the restricted generator, the action clause holds by
  `factorAction_apply_coordinates`. The ordered norm is the product of the translates by
  `orderedNorm_units_val` and `ofArtinian_symm_prod_iterate`.

The adjoint clause for the same coordinates is `adjointNormsOnFactors_ofArtinian` from the
module `AdjointFactors`, applied at `γ_L`, which is regular by `regular_baseChange`. This
follows the treatment of norms of twisted regular elements in Labesse, Astérisque 257
(1999), §2.5.
