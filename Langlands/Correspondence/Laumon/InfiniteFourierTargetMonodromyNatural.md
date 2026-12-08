# The generic monodromy at `∞'` of a Fourier transform is its nearby stalk, naturally

Module `Langlands.Correspondence.Laumon.InfiniteFourierTargetMonodromyNatural`. It imports
`FiniteTargetOriginMonodromyProof` and `LocalFourierOriginPhaseLiftInputs`.

## Main result

`infiniteFourierTargetMonodromyNatural` proves `InfiniteFourierTargetMonodromyNaturalStatement`
(module `LocalFourierOriginPhaseLiftInputs`). Let `k` be a finite field, `ℓ` a prime different
from its characteristic, `ψ` an additive character and `n` an integer. For every bounded
constructible complex `K` on the affine line there is a `ℚ̄_ℓ`-linear isomorphism `θ K` from the
generic monodromy of `𝓗ⁿ(𝓕ψ(K))|η'_∞'` onto the degree-`n` stalk at the closed point of the
nearby cycles, on the identity chart of the henselian trait at `∞'`, of the restriction of the
compactified transform. Each `θ K` intertwines the Galois actions. The family is natural: for
`g : K ⟶ K'`, `θ K'` carries the stalk map of `𝓗ⁿ(𝓕ψ(g))|η'_∞'` to the map of nearby stalks
induced by `g`. This is the identification of SGA 7 XIII, Proposition (2.1.4), in the form natural
in `K` used in Laumon 1987, Proposition (2.3.3.1) (iii).

The witness is `θ K = infiniteFourierTargetMonodromyEquiv ℓ ψ K n`, and its equivariance is
`isLocalFourierStalkIdentification_infiniteFourierTargetMonodromyEquiv` (both in module
`InfiniteFourierTargetMonodromy`). This module proves the naturality clause.

## Declarations

- `comp_comp_eq_of_squares`: pasting two commutative squares side by side, in any category.
- `comp_map_comp_eq_of_squares`: pasting a commutative square with the image under a functor `F`
  of a second commutative square.
- `dualChartFourierIso_naturality`: the identification of the restriction of the compactified
  transform to the dual chart with the arithmetic transform is natural in `K`. It is the
  composite of the compatibility of the bounded constructible pullback with the inclusion
  (`boundedConstructibleUpperStarCompatibility`) and the restriction isomorphism of the
  extended kernel (`extendedFourierKernelRestrictionIso`), both natural isomorphisms.
- `infiniteFourierGenericRestrictionIso_naturality`: the generic restriction isomorphism
  `Lj^* Lg^* C(K) ≅ Lγ^* 𝓕ψ(K)` carries `Lj^* Lg^* C(g)` to `Lγ^* 𝓕ψ(g)`. The isomorphism is a
  composite of two composition isomorphisms of derived pullbacks and of `Lγ^*` applied to the
  previous identification; the three naturality squares are pasted.
- `strictGenericToFourierHom_comp_map`: `strictGenericToFourierHom` carries composition with
  `L(j ≫ g)^* C(g)` to composition with `Lγ^* 𝓕ψ(g)`.
- `infiniteFourierEndHomologyIso_naturality`: the identification `Hⁿ(Lb^* 𝓕ψ(K)) ≅ b^* 𝓗ⁿ(𝓕ψ(K))`
  on the punctured trait at `∞'` carries `Hⁿ(Lb^* 𝓕ψ(g))` to the map induced by
  `𝓗ⁿ(𝓕ψ(g))|η'_∞'` (from `homologyUpperStarAdicIso_naturality`).
- `infiniteFourierMonodromyHom_comp_map`: `infiniteFourierMonodromyHom` carries composition with
  `Lγ^* 𝓕ψ(g)` to the stalk map `lisseStalkMap` of `𝓗ⁿ(𝓕ψ(g))|η'_∞'` (from
  `fieldBaseChangeMonodromyHom_comp_map`).
- `infiniteFourierGenericMap`: the action of `g` on the morphisms
  `Lπ^*(Λ[-n]) ⟶ Lε^* B^nr` on the geometric generic fibre, by composition with `Lε^* B(g)^nr`,
  where `B(g)` is the map of trait restrictions of the compactified transforms
  (`infiniteFourierTargetComplexMap`).
- `infiniteFourierGenericMonodromyHom_comp_map`: the parametrization of the generic monodromy
  carries `infiniteFourierGenericMap` to the stalk map of `𝓗ⁿ(𝓕ψ(g))|η'_∞'`. It chains
  `genericToStrictGenericHom_comp_map`, `strictGenericToFourierHom_comp_map` and
  `infiniteFourierMonodromyHom_comp_map`.
- `infiniteFourierGenericStalkHom_comp_map`: the parametrization of the nearby stalk carries
  `infiniteFourierGenericMap` to the map of nearby stalks induced by `g`. It combines
  `genericToNearbyStalkHom_natural` and `pointSectionsHomEquiv_symm_comp`.
- `infiniteFourierTargetMonodromyEquiv_natural`: the naturality of
  `infiniteFourierTargetMonodromyEquiv`, from the two previous statements by
  `linearEquivOfBijectivePair_natural`.

The comparisons between two spellings of the same morphism are closed with `exact_opaque` and
`exact_opaque_unfolding` (modules `Langlands.Tactic.ExactOpaque` and
`Langlands.Tactic.OpaqueElaboration`), after unfolding the definitions whose bodies contain the
constants kept opaque.

## References

- P. Deligne, *Le formalisme des cycles évanescents*, in *Groupes de monodromie en géométrie
  algébrique (SGA 7 II)*, LNM 340 (1973), Exposé XIII, Proposition (2.1.4), printed p. 100.
- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), Proposition (2.3.3.1) (iii), printed p. 161.
