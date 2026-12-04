# Vanishing of `ℓ`-adic nearby cycles from the residue field

The module `Langlands.Correspondence.Laumon.NearbyCyclesIntegralVanishing` shows that the
restricted nearby cycles of the strict chart vanish with `ℚ̄_ℓ` coefficients once they vanish for
the reduction modulo the maximal ideal of an integral model. All declarations are in the
namespace `Langlands.Henniart.Laumon`.

## Setting

`k` is a field, `A` a commutative ring with `ι : A →+* endStrictRing k`, and `f : X ⟶ Spec A`.
The strict chart, its special fibre and the nearby cycles functor `chartNearbyCycles` are those of
`Langlands.Correspondence.Laumon.NearbyCycles`. `E` is a finite extension of `ℚ_ℓ` inside `ℚ̄_ℓ`,
with ring of integers `𝒪_E` and residue field `𝔽_E`. The coefficient rings are the condensed
rings of `𝒪_E`, `𝔽_E`, `E` and `ℚ̄_ℓ`. The coefficient changes are
`Profinite.padicIntegersRingObjToResidueField`, `padicIntegersRingObjToContinuousMapRingObj`
(`𝒪_E ⟶ E`) and `Profinite.padicSubfieldRingObjToPadicAlgCl` (`E ⟶ ℚ̄_ℓ`).

The schemes `X`, the strict chart, its special fibre, the generic and total spaces of
`traitNearbyModel ι f`, and the open `V` of the special fibre are assumed quasi-compact and
quasi-separated. `B₀` is a complex of `𝒪_E`-module objects on `X_proét` that is bounded below
(`B₀.IsGE d`) and derived complete (`derivedCompleteIntegers ℓ E X B₀`).

## Main results

| Declaration | Statement |
| --- | --- |
| `isZero_leftDerivedFunctor_extendScalars_obj` | the derived extension of scalars along a coefficient change whose extension of scalars preserves finite limits sends zero objects to zero objects |
| `derivedCompleteIntegers_chartNearbyCycles` | the nearby cycles of a derived complete `𝒪_E`-complex are derived complete |
| `isZero_restrict_chartNearbyCycles_of_residueField` | if `V^* Ψ(𝔽_E ⊗ᴸ B₀) = 0`, then `V^* Ψ(B₀) = 0` |
| `isZero_restrict_chartNearbyCycles_padicAlgCl_of_residueField` | if `V^* Ψ(𝔽_E ⊗ᴸ B₀) = 0`, then `V^* Ψ(ℚ̄_ℓ ⊗ᴸ_E (E ⊗ᴸ_{𝒪_E} B₀)) = 0` |

Here `Ψ` is `chartNearbyCycles` with the indicated coefficients and `V^*` is the derived pullback
along the open immersion `V.ι`.

## Proofs, as implemented

- `isZero_leftDerivedFunctor_extendScalars_obj`: when the extension of scalars is exact, its left
  derived functor is isomorphic to the levelwise functor `mapDerivedCategory`
  (`Functor.leftDerivedFunctorIsoMapDerivedCategory`), which preserves zero objects.
- `derivedCompleteIntegers_chartNearbyCycles`: `Ψ = i^* R j_* ε^* p^*` (`chartNearbyCycles`), and
  each functor preserves derived completeness. This uses the weil-conjectures lemmas
  `derivedCompleteIntegers_leftDerivedUpperStar_obj` and
  `derivedCompleteIntegers_rightDerivedLowerStar_obj`.
- `isZero_restrict_chartNearbyCycles_of_residueField`: `V^* Ψ(B₀)` is derived complete by the
  previous lemma. Its reduction `𝔽_E ⊗ᴸ V^* Ψ(B₀)` is identified with `V^* Ψ(𝔽_E ⊗ᴸ B₀)`. One
  isomorphism is the commutation of extension of scalars with pullback
  (`derivedUpperStarExtendScalarsIso`). The other is the coefficient change map of nearby cycles,
  `nearbyCyclesCoefficientMap`, which is an isomorphism on bounded below complexes by the Library
  proof `nearbyCyclesReduction`. The derived Nakayama lemma
  `isZero_of_derivedCompleteIntegers_of_isZero_derivedReduction` then gives `V^* Ψ(B₀) = 0`.
- `isZero_restrict_chartNearbyCycles_padicAlgCl_of_residueField`: extension of scalars along
  `𝒪_E ⟶ E` and then `E ⟶ ℚ̄_ℓ` keeps `V^* Ψ(B₀)` zero (first lemma). The result is identified
  with `V^* Ψ(ℚ̄_ℓ ⊗ᴸ_E (E ⊗ᴸ_{𝒪_E} B₀))` by `derivedUpperStarExtendScalarsIso` and the coefficient
  change maps of nearby cycles. These maps are isomorphisms on bounded below complexes by the
  Library proof `nearbyCyclesRationalization`. Extension of scalars to `E` keeps `B₀` bounded
  below (`isGE_leftDerivedFunctor_extendScalars_obj`).

## Source

The argument is the standard passage from torsion to `ℓ`-adic coefficients for nearby cycles:
nearby cycles commute with change of coefficients, and a derived complete complex whose reduction
modulo the maximal ideal vanishes is zero. G. Laumon, *Transformation de Fourier, constantes
d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), states the local
acyclicity of Katz–Laumon 1985, Théorème (2.4.4), for `ℚ̄_ℓ`-sheaves as Théorème (1.3.1.2). Its
consequence for vanishing cycles is Remarque (1.3.1.3) (both printed p. 146). The proof of
Proposition (2.3.3.1)(i), printed p. 161, applies them. In the `ℓ`-adic formalism these results
follow from their torsion versions. This module carries out that reduction in the pro-étale
categories.
