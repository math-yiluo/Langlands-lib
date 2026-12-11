# Field factors of a reduced Artinian ring and automorphisms

This module provides generic commutative algebra for the field-factor clauses of
`UnramifiedSimilitudeRegularClassDescription`.

- `RegularFieldFactors.ofArtinian A`: a reduced commutative Artinian ring `A` as the product
  of its residue fields `A/𝔪`. The maximal ideals are enumerated by `maximalEnum`, and the
  coordinates come from the Chinese remainder isomorphism `IsArtinianRing.equivPi`.
- `factorAction σ`: a ring automorphism `σ` of `A` permutes the maximal ideals by
  `𝔪 ↦ σ⁻¹(𝔪)` (`maximalComap`, `factorIndex`) and induces isomorphisms of the residue fields
  (`Ideal.quotientEquiv`). `factorAction_apply_coordinates` and
  `factorAction_iterate_coordinates` show that in field coordinates `σ` and its iterates are
  the induced action on the factors.
- `involution_fixedField_quadratic`: an involutive automorphism `τ` of a characteristic-zero
  field `K` other than the identity has fixed field of index `2`, and the norm from `K` to the
  fixed field is `x ↦ τ(x) x`. The proof uses Artin's theorem for the group `{1, τ}`
  (`FixedPoints.finrank_eq_card`) and the Galois description of the norm as the product of
  the conjugates.
- `fixedFactor_quadratic`: if `σ` is an involution and `𝔪` is fixed by the permutation, then
  `σ` induces an involution `fixedFactorAut σ i` of `A/𝔪`. If moreover some `σ(a) - a` is not
  in `𝔪`, this involution is not the identity, so it is quadratic with norm `x ↦ τ(x) x`.
- `exchangedFactor_norm`: if `σ` is an involution exchanging two factors `i ≠ σ(i)`, then
  for every unit `y` of the factor `i` there is a unit `x` of the product with `x_i = 1`
  whose product `σ(x) x` equals `y` at `i`. Its value at the partner factor is the transport
  of `y`.

These are the field-factor computations behind the description of the centralizer of a
regular element as a product of fields with the induced involution, as in Labesse,
Astérisque 257 (1999), §2.5.
