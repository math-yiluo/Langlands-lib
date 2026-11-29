# Pullback of torsor classes and of monodromy characters

Let `f : X ⟶ Y` be a morphism of schemes and `M` a finite abelian group. This module computes the
pullback map `H¹(Y_ét, M) → H¹(X_ét, M)` on torsor classes and on monodromy characters. The result
identifies, for `M = ℤ/p`, the map on `H¹(−, 𝔽_p)` of Katz (1986), (1.4.4)–(1.4.5), pp. 79–80,
with precomposition by the map of fundamental groups `pullbackPathHom f x`.

## Torsor classes

`etaleTorsor_classH1_pullback` assumes `X` connected. For an `M`-torsor `t` over `Y`
(weil-conjectures's `Scheme.EtaleTorsor`), the pullback map sends the class of `t` to the class
of its base change `t.pullback f`. The pullback map is `Etale.cohomologyMap f` followed by the
identification `Scheme.upperStarConstantSheafIso` of `f^* M` with the constant sheaf `M`.
The proof combines four weil-conjectures results.

- `Sheaf.Torsor.etale_torsor_h1_functoriality`: the pullback of the class of the sheaf torsor
  `T` of `t` is the class of a torsor `T'` under `f^* M`. It comes with an isomorphism from the
  inverse image of the sheaf of `T` to the sheaf of `T'`, compatible with the actions on unit
  sections.
- `Etale.scheme_torsor_pullback_compatible` gives such an isomorphism to the sheaf of a second
  torsor `R` under `f^* M`. Here `R` is the transport of the sheaf torsor of `t.pullback f`
  along the inverse of the constant sheaf identification.
- `Etale.etale_torsor_unit_action_unique`: the composite of the two isomorphisms, from the sheaf
  of `T'` to that of `R`, is equivariant. So `T'` and `R` are equivalent torsors.
- `Sheaf.Torsor.classH1_eq_map_of_equivariant`, with the identity on sections, shows that the
  class of the transport of `R` is the image of the class of `R` under the identification.

`constantZModPullback_classH1` is the case `M = ℤ/p`, lifted to universe `u + 1`, for the
pullback map `constantZModPullback p f 1` of `Langlands.Correspondence.Laumon.ArtinSchreierComparison`.

## Characters of fundamental groups

- `bijective_comp_iff_of_continuousMulEquiv`: precomposition with a continuous homomorphism
  `ψ : A → B` is bijective on continuous `K`-valued homomorphisms if and only if it is bijective on
  `K'`-valued ones, for an isomorphism of topological monoids `K ≃ₜ* K'`.
- `toAutContinuousMonoidHom F G` is Mathlib's `toAut F G : G →* Aut F`, for a fundamental group
  `G` of a fibre functor `F` of a Galois category, as a continuous homomorphism.
  `bijective_comp_toAut` states that precomposition with it is bijective on continuous
  characters. The proof uses `toAut_bijective` and the continuity of the inverse
  (`toAutHomeo`).
- `pullbackPathContinuousHom f x` is `pullbackPathHom f x : π₁(X, x) → π₁(Y, f ∘ x)` as a
  continuous homomorphism (`continuous_pullbackPathHom`).
- `toAut_fundamentalGroupMap` concerns fundamental groups `GX`, `GY` in the universe of the
  schemes. There, `pullbackPathHom f x` corresponds under `toAut` to weil-conjectures's
  `fundamentalGroupMap` along the path `pullbackFiberIso f x`. Both act on the fibre of `P` at
  `f ∘ x` by transporting the action on the fibre of `f^* P` at `x`.

## Pullback on `H¹` and characters

`bijective_classH1_pullback_iff` assumes `X` and `Y` connected, and fixes a geometric point `x`
of `X` and a finite discrete abelian group `M`. The pullback map `H¹(Y_ét, M) → H¹(X_ét, M)` is
then bijective if and only if precomposition with `pullbackPathContinuousHom f x` is a bijection
from the continuous homomorphisms `π₁(Y, f ∘ x) → M` to those `π₁(X, x) → M`. The proof chooses
small fundamental groups `GX`, `GY` (`exists_isFundamentalGroup`). It identifies `H¹` with their
continuous characters by `Scheme.EtaleTorsor.sheafHEquivContinuousMonoidHom`. Every class is a
torsor class (`Scheme.EtaleTorsor.bijective_classH1`), so the torsor class pullback above and
`Scheme.EtaleTorsor.monodromy_pullback` turn the pullback map into precomposition with
`fundamentalGroupMap`. `toAut_fundamentalGroupMap` and `bijective_comp_toAut` transfer this to
`Aut (fiber x)` and `Aut (fiber (x ≫ f))`.

`bijective_constantZModPullback_iff` is the case `M = ULift (ZMod p)`. There
`bijective_comp_iff_of_continuousMulEquiv` replaces `Multiplicative (ULift (ZMod p))` by
`Multiplicative (ZMod p)`: `constantZModPullback p f 1` is bijective if and only if `χ ↦ χ ∘
pullbackPathHom f x` is a bijection of continuous `𝔽_p`-characters.
