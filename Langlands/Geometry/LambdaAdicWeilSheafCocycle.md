# The Weil cocycle of the derived carrier of a Weil sheaf

Let `F` be a Weil sheaf on `X₀` over a finite field `k` with constructible condensed carrier.
For a lift `Fj` of the `j`-th Frobenius power to the geometric fibre `X̄` with
`Fj = F^{(N j)} ≫ Frʲ` (`F` the absolute Frobenius, `Fr` the geometric Galois Frobenius,
`N = FiniteField.frobeniusExponent k`), the Library's
`LambdaAdicWeilSheaf.derivedFrobeniusIso F hF j Fj hFr` identifies the derived pullback
`Fj^* (derivedCarrier F hF)` with `derivedCarrier F hF`. It is the composite of three
identifications:
* `singlePullbackIso`, the derived pullback in degree zero;
* `fibreFrobeniusPullbackIso`, which trivializes the absolute Frobenius;
* `condensedFrobeniusPowIso`, the iterated Weil structure `φ_j` of `F`.

The main result of this module is the cocycle law.

`derivedFrobeniusIso_comp_hom`: for lifts `Φ` of the Frobenius and `Fj` of its `j`-th power,
```
(derivedFrobeniusIso F hF (j + 1) (Φ ≫ Fj) hs).hom =
  (boundedConstructibleUpperStarComp Λ ℓ Φ Fj).hom.app (derivedCarrier F hF) ≫
    (ordinaryPullback ℓ Φ).map (derivedFrobeniusIso F hF j Fj hj).hom ≫
    (derivedFrobeniusIso F hF 1 Φ h1).hom
```
This is the form used in `LambdaAdicWeilSheafData` for the coherence of a Weil structure with
all Frobenius powers (Deligne, *La conjecture de Weil II*, 1.1.14). Here
`Λ = Profinite.padicAlgClRingObj ℓ`.

## Derived pullback in degree zero

- `leftDerivedFunctorFactorIso_hom_app_singleFunctor_obj` (generic): on an object placed in
  degree zero, the isomorphism of left derived functors induced by `A ≅ B ⋙ B'` of exact functors
  is that isomorphism placed in degree zero. The proof uses the package's
  `leftDerivedFunctorCompIso_hom_app_singleFunctor_obj` and
  `leftDerivedFunctorNatIso_hom_app_singleFunctor_obj`.
- `singlePullbackIso_comp` (and `singlePullbackIso_comp_iso`): `singlePullbackIso` is
  compatible with `boundedConstructibleUpperStarComp` and the package's `upperStarCompOver`.

## Frobenius trivializations

`frobeniusTrivialization ℓ hp hX n g f hf : f^* ≅ g^*` for `f = F^{(n)} ≫ g` on module objects
over `Λ` is `upperStarCongr`, `upperStarComp` and the package's trivialization
`upperStarIterateFrobeniusIso`.
- `upperStarIterateFrobeniusIso_add_hom` gives its additivity in the exponent. It is obtained by
  conjugation from the package's `ProEtale.lowerStarIterateFrobeniusIso_add` and
  `conjugateEquiv_upperStarIterateFrobeniusIso_hom_app_hom`.
- `frobeniusTrivialization_trans`, `_precomp`, `_postcomp` and `_comp` give its compatibility
  with composition on either side and with sums of exponents. Equalities of pulled-back
  transports are handled by the generic lemmas `upperStarCongr_chain`,
  `upperStarCongr_chain₄₁` and `upperStarCongr_chain₂₁`.
- `fibreFrobeniusPullbackIso_eq'` and `fibreFrobeniusPullbackIso_comp`: the Library's
  `fibreFrobeniusPullbackIso` is a Frobenius trivialization on the geometric fibre. For
  `Φ ≫ Fj` it is the composite of those for `Φ` and `Fj`, read through `upperStarCompOver` and
  `fibreGaloisFrobenius_succ_hom` (`Fr^{j+1} = Fr¹ ≫ Frʲ`).

## Pullback along an automorphism as pushforward along its inverse

- `lowerStarInvAdjunction_unit_app_trans`: the units of the adjunctions `(e⁻¹)_* ⊣ e_*` compose
  for `E = a ≫ b`. On underlying sheaves it is the package's
  `ProEtale.lowerStarUnit_app_comp_map_lowerStarFactor_inv`, after the units and the composites
  of composition and transport isomorphisms are written as `lowerStarUnit` and
  `lowerStarFactor`.
- `upperStarIsoLowerStarInv_hom_app_trans` (and the variant
  `upperStarIsoLowerStarInv_hom_app_trans'`) is the pseudofunctoriality of
  `CondensedRing.upperStarIsoLowerStarInv`. The isomorphism for `E` followed by the
  composition isomorphism of pushforwards is the composition isomorphism of pullbacks followed
  by the isomorphisms for `a` and `b`. The proof is by adjoint transposition. Three unit lemmas
  are used: `upperStarLowerStarAdjunction_unit_app_comp_map_upperStarIsoLowerStarInv`
  (`Adjunction.unit_leftAdjointUniq_hom_app`), `..._upperStarComp` (`unit_conjugateEquiv` with
  the package's `conjugateIsoEquiv_upperStarComp`) and `..._upperStarCongr_inv`.

## ℓ-adic pushforwards and the comparison of models

- `adicLowerStarCongr_hom_app_rfl`, `adicLowerStarCongr_inv_app_eq`,
  `adicLowerStarComp_inv_app_comp_adicLowerStarCongr_hom_app` and
  `adicLowerStarComp_inv_app_comp_map_adicLowerStarId_hom_app` are the transport and unit laws
  of the package's composition isomorphisms `adicLowerStarComp` of pushforwards of ℓ-adic
  sheaves. The left unit law comes from the package's `lowerStarComp_id_left_hom_app`.
- `lowerStarCongr_inv_app_comp_adicLowerStarCompCondensedModIso_inv_app` and
  `lowerStarComp_inv_app_comp_map_adicLowerStarCompCondensedModIso_inv_app` show that the
  comparison `adicLowerStarCompCondensedModIso` of the two models of ℓ-adic sheaves is
  compatible with transports and with composition. The second is the inverse form of the
  package's `adicLowerStarCompCondensedModIso_hom_app_comp_lowerStarComp_inv_app`.

## Recursion of the iterated Weil structure

- `frobeniusPowOneComparison` is the canonical isomorphism `((Fr¹)⁻¹)_* ≅ (Fr⁻¹)_*` that starts
  the package's `WeilSheaf.frobeniusPowIso F 1`, so `frobeniusPowIso_one` holds
  (`F.frobeniusPowIso 1 = frobeniusPowOneComparison ≪≫ F.obj.str`). It is natural
  (`frobeniusPowOneComparison_hom_naturality`).
- `adicLowerStarCongr_hom_app_comp_adicLowerStarComp_inv_app_frobenius` and
  `frobeniusPowIso_succ_hom_eq`: in terms of `(Fr^{j+1})⁻¹ = (Frʲ)⁻¹ ≫ (Fr¹)⁻¹`, the package's
  recursion of `frobeniusPowIso` reads `φ_{j+1} = φ₁ ∘ ((Fr¹)⁻¹)_* φ_j`.
- `condensedPullbackIso ℓ e F₀ φ` is, for an automorphism `e` of a scheme and
  `φ : (e⁻¹)_* F₀ ≅ F₀`, the isomorphism `e^*` of the condensed carrier built like
  `condensedFrobeniusPowIso`. `condensedPullbackIso_trans` is its compatibility with
  `e = a ≫ b`. It is proved for arbitrary automorphisms. With
  `condensedFrobeniusPowIso_eq_condensedPullbackIso` it gives `condensedFrobeniusPowIso_succ`:
  `φ_{j+1} = φ₁ ∘ (Fr¹)^* φ_j` on the condensed carrier, read through
  `(Fr^{j+1})^* = (Fr¹ ≫ Frʲ)^* ≅ (Fr¹)^* ∘ (Frʲ)^*`.

## The cocycle

In the section `WeilCocycle`, all identities are combined at the level of isomorphisms:
- `singleIso_trans` and `ordinaryPullback_mapIso_singleIso_trans_singlePullbackIso` (the
  naturality of `singlePullbackIso`);
- `singlePullbackIso_comp_iso` and `fibreFrobeniusPullbackIso_comp_iso`;
- the naturality of `fibreFrobeniusPullbackIso`.

Together with `condensedFrobeniusPowIso_succ` they give
`fibreFrobeniusPullbackIso_trans_condensedFrobeniusPowIso_comp`. Then
`derivedFrobeniusIso_comp_iso` follows from `derivedFrobeniusIso_eq_trans`, and
`derivedFrobeniusIso_comp_hom` is its component form.
