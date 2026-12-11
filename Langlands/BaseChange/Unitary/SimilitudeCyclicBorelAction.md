# Cyclic actions on Borel data induced by group automorphisms

Module: `Langlands.BaseChange.Unitary.SimilitudeCyclicBorelAction`.

`PrincipalSeries.CyclicBorelAction B` (module `SimilitudeSphericalSeparation`) records a
finite-order automorphism of a group with Borel data `B` that preserves the torus, the
unipotent radical and the level, together with an automorphism of the Weyl group `B.W`
compatible with the torus action. This module constructs such actions from group
automorphisms and applies the construction to the generator of an unramified similitude
datum `D` (`UnramifiedSimilitudeDatum`), on the upper similitude group and on its standard
Levi subgroups extended from the base.

## Generic constructions

For an automorphism `θ` of a group `G`:

- `restrictMulAut θ H hH` is the restriction of `θ` to a subgroup `H` with
  `θ x ∈ H ↔ x ∈ H`; `restrictMulAut_pow_apply`, `restrictMulAut_pow_eq_one` compute its
  powers.
- If `θ` preserves a subgroup `M`, it preserves the normalizer and the centralizer of `M`
  (`normalizer_mem_iff_of_mem_iff`, `centralizer_mem_iff_of_mem_iff`), and
  `weylMulAut θ M hM` is the induced automorphism of the relative Weyl quotient
  `Weyl M = N(M)/Z(M)`, with `weylMulAut_mk` and `weylMulAut_torusAction`
  (`θ (w · t) = (weylMulAut θ w) · θ t`).
- `mem_iff_of_mapsTo_of_pow_eq_one`: a finite-order automorphism that maps a subgroup into
  itself preserves it.
- `CyclicBorelAction.ofMulAut B θ d hd hθ hM hU hK` is the cyclic action of an automorphism
  `θ` with `θ ^ d = 1` preserving the torus, the radical and the level, with Weyl
  automorphism `weylMulAut θ`.
- `CyclicBorelAction.ofRestrict B H hH hMH θ …` is the cyclic action on the restricted Borel
  data `B.restrict H hH hMH` of a closed subgroup `H` containing the torus and preserved by
  `θ`.

## The generator of an unramified similitude datum

For `D : UnramifiedSimilitudeDatum F n`, `D.action` is the generator acting on the upper
similitude group through the cyclic generator of the coefficient algebra.

- `linearMatrix_action`: it acts entrywise on matrix coordinates by `D.coefficientAction`.
- `action_mem_T_iff`, `action_mem_N_iff`: it preserves the diagonal torus and the upper
  unitriangular radical.
- `continuous_of_baseScalar`: a ring automorphism of the upper coefficient algebra fixing the
  base scalars `baseScalar` is continuous, since it is linear over `ℚ_p` and the coefficient
  algebra is a finite-dimensional Hausdorff `ℚ_p`-vector space; hence
  `continuous_coefficientAction`, `continuous_coefficientAction_symm`,
  `continuous_matrixAction`, `continuous_ambientAction` and `continuous_action`.
- In a finite product of nonarchimedean local fields, the integral elements are those whose
  products with topologically nilpotent elements are topologically nilpotent
  (`tendsto_pow_zero_pi_iff`, `forall_valuation_le_one_iff`); therefore a ring automorphism
  that is a homeomorphism preserves the product of the valuation rings
  (`forall_valuation_le_one_map_iff`). With `ambientAction_val_mem_order_iff` this gives
  `action_mem_hyperspecial_iff`: the generator preserves the hyperspecial subgroup.
- `coefficientAction_apply_eq_zero`: the generator only mixes coefficient components above
  the same base component; `action_mem_extendStandardLevi_iff`: it preserves every standard
  Levi subgroup `D.extendStandardLeviShape P` extended from the base.
- `cyclicBorelAction` and `leviCyclicBorelAction P` are the resulting cyclic actions on the
  principal-series Borel data of the upper similitude group and of
  `D.upper.standardLevi (D.extendStandardLeviShape P)`. Their automorphisms are `D.action`
  and its restriction, and their degree is `D.degree`
  (`cyclicBorelAction_automorphism`, `cyclicBorelAction_degree`,
  `leviCyclicBorelAction_automorphism`, `leviCyclicBorelAction_degree`).

## Provenance

The generator `σ` of the unramified extension acts on the unramified unitary similitude
group over the extension, preserving the diagonal torus, the Borel subgroup and the
hyperspecial subgroup; this is the setting of the twisted trace formula in Labesse
(Duke Math. J. 61, 1990, Propositions 7′ and 9). The continuity and integrality arguments are
the Library's own: they derive the statements from the axioms of the datum.
