# Spherical character values in a strict diagonal chamber

For a $p$-adic field $F$, let $q$ denote its residue cardinality and $M(\rho)$
the multiset `borelJacquetMultiset F ρ` of normalized weights on the integral
diagonal fixed vectors in the Borel Jacquet module. The internal expression
`kpSphericalChamberTrace` is

$$
  \sqrt{q^{-\mathrm{regularElementaryRho}(\nu)}}
  \sum_{b\in M(\rho)} \prod_i b_i^{\nu_i}.
$$

Its normalization comes from `leviModulus_singletonLevi_of_ord` and
`borelJacquetWeightTrace`. The expression is defined for all integer tuples.
For strictly decreasing orders $\nu_i=\operatorname{ord}(a_i)$,
`kp_spherical_character` identifies any `HasCharacterValue` of an irreducible
admissible spherical representation at $\operatorname{diag}(a)$ with this
expression. In particular the value is unaffected by multiplying individual
entries by units of the valuation ring. The theorem assumes the local character
value exists.

## Proof

* `kp_borelJacquetIntegralFixed_eq_top` uses a nonzero spherical vector. Its
  orbit spans by irreducibility. Iwasawa decomposition sends each orbit vector
  in the quotient to a diagonal translate of the original class, because the
  unipotent acts trivially there and the maximal compact fixes the vector.
  The integral diagonal fixes these translates by commutativity. The equality
  `borelJacquetNormalization` transfers this assertion to normalized invariants.
* `kp_borelJacquet_nontrivial` transfers the nonzero class furnished by
  `Jacquet.sphericalBorelJacquet_fixed_nonzero` at level zero through the
  equivalence of the two coinvariant models. Smoothness and a nonzero spherical
  vector suffice here.
* For the character identity, strict decrease of orders gives strict increase
  of valuations. `Jacquet.principalLevelBorelContraction` applies at every
  positive principal level. These compact open subgroups form a basis, so
  `Jacquet.characterValue_eq_of_iwahoriContractions` identifies the given
  value with a character value on the unnormalized Jacquet module. The first
  result identifies the entire quotient with the finite-dimensional space of
  integral diagonal invariants, hence the latter value is the ordinary trace.
  `Parabolic.jacquetModuleEquiv_leviCoinvariants` transports the Levi action.
  Removing its half-modulus gives the lattice action at $\nu$ by
  `borelJacquetLatticeAction_apply_eq_of_ord`. Taking traces and restoring the
  half-modulus gives the displayed expression.
