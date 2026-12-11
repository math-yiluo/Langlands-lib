# The adjoint twist of unramified principal series

This module proves `PrincipalSeries.InducedCenterAdjointTwist` from
[SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md), as the theorem
`PrincipalSeries.inducedCenterAdjointTwist`. Given an `AdjointComparison Q` between a
`RationalBorelModel` of `G` and one of its adjoint group `A`, with induced centre as kernel:

1. the group quotient `Q.pG : G → A` and the torus quotient `Q.pT : M → M_A` are surjective;
2. every unitary unramified character `χ` of `M` is `ξ|_M · (ψ ∘ Q.pT)`, where `ξ = ξ_c ∘ Q.cG`
   for a unitary character `ξ_c` of the cocentre points, `ξ` is trivial on the level, and `ψ` is
   a unitary unramified character of `M_A`;
3. `twist ξ⁻¹ I(χ)` is equivalent to the inflation `I(ψ) ∘ Q.pG`.

The mathematics is Labesse (1990), Proposition 8 and the adjoint-type discussion,
pp. 525–526, and Li (1992), Corollary 2.6, p. 754.

## Surjectivity

`rationalPoints_map_surjective_of_affine` reduces surjectivity on rational points to
surjectivity on coefficient points. `Langlands.GroupScheme.inducedTorusQuotientPointSurjectivity`
(Hilbert 90 for the induced torus) applies to the fppf quotients by the induced centre:
`Q.quotient` on the group, via `quotient_isFppfQuotient`, and `Q.quotientTorus` on the torus.
This gives `pG_surjective` and `pT_surjective`.

## The bounded part and the centre

`RationalBorelModel.boundedSubgroup` is the image in `G` of the common kernel of `v ∘ χ` over
all rational characters `χ`, for the valuation `v` of `k`. It contains the level
(`level_le_boundedSubgroup`, by integrality of characters on the points of the reductive model)
and the unipotent radical (`radical_le_boundedSubgroup`, as characters are trivial on unipotent
groups).

`torusModel` reads the integral torus as an integral model of the generic maximal torus, and
`torusModelHom` maps it into the reductive model over `torusToBorel ≫ borelMap`. Points of the
generic torus with unit values under every rational character are integral points of the
integral torus (`mem_torusModel_integralPoints`). The proof splits the torus over the maximal
unramified extension (`IntegralModel.exists_isIso_genericSplitTorusHom_baseChangeUnramified`) and
descends the valuation condition (`characterValuationKernelDescent_proof`). Hence bounded torus
points lie in the torus level (`torusPoints_mem_torusLevel`).

`AdjointComparison.torusPoints_center_mem_torusLevel`: let `z` be a point of the centre whose
cocentre image equals that of a bounded element. Then `z` lies in the torus level. Indeed, the
bounded part is the preimage of the bounded part of the cocentre torus
(`Kottwitz.Cocenter.characterValuationKernel_eq_comap`), so the image of `z` in `G(k)` is
bounded. Then `z` is bounded in the centre torus by `characterValuationKernel_comap_center_le`
from [CenterCharacterMultiples](../../GroupScheme/Reductive/CenterCharacterMultiples.md).

## Choice of the characters

`exists_cocenter_character` applies `exists_unitary_extension` from
[UnitaryCharacterExtension](../../Group/UnitaryCharacterExtension.md) to the commutative group
of cocentre points. The map `c` is the cocentre image of the bounded part, `s` is the cocentre
image of the centre, and `θ = χ` on the centre. Its hypothesis holds because, by the previous
paragraph, a centre point whose cocentre image is that of a bounded element lies in the torus
level, where `χ` is trivial. The result `ξ_c` is unitary, trivial on the cocentre image of the
bounded part, and agrees with `χ` on the centre.

`exists_descended_character` forms `ψ₀ = χ · (ξ|_M)⁻¹`. The kernel of `Q.pT` consists of centre
points (`exists_center_of_pT_eq_one`, from the fppf quotient property of `Q.quotientTorus`),
where `ψ₀` is trivial, so `ψ₀` descends along the surjection `Q.pT`
(`MonoidHom.liftOfRightInverse`) to `ψ`. `ψ` is unramified because `Q.pT` maps the torus level
onto the adjoint torus level (`Q.pT_torusLevel`) and both `χ` and `ξ` are trivial there. It is
unitary because `χ` and `ξ` are.

## The representation equivalence

The equivalence is `nonempty_equiv_twist_principalSeries` from
[PrincipalSeriesInflation](PrincipalSeriesInflation.md), applied to `p = Q.pG`. Its hypotheses
are proved here:

- `continuous_pG`: `M.points` and `MA.points` are homeomorphisms for the rational point
  topology, and maps of affine schemes are continuous on rational points
  (`continuous_rationalPointMap`).
- `RationalBorelModel.secondCountableTopology_group` and `RationalBorelModel.t2Space_group`:
  transported along `M.points` from
  `Aubert.General.RationalPointFamily.reductiveRationalPoint_secondCountable` and
  `rationalPoint_t2Space`.
- `pG_torus`: `Q.pG` restricts to `Q.pT` on the torus (`AdjointComparison.pG_on_torus`).
- `pG_mem_radical`, `exists_radical_pG`: on the unipotent radical, `Q.pG` is the point map of
  the isomorphism `Q.radicalIso` (`pG_radical`, from `radical_square` and `borel_square`), so it
  maps `U` onto `U_A`.
- `mem_torus_of_pG_eq_one`: the kernel of `Q.pG` consists of images of centre points, by the
  fppf quotient property of `Q.quotient`, and so lies in the torus.
- `ξ` is trivial on `U` and on the level because both lie in the bounded part.
