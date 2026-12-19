# Torus models in reductive models over a local field

This module proves that a model morphism from a reductive model of a maximal
torus into a reductive model of the ambient group is a closed subgroup that is
a maximal torus on every fibre over \(\operatorname{Spec} \mathcal O_F\).

## Declaration

- `Langlands.GroupScheme.IntegralModel.Hom.isClosedSubgroup_isFibrewiseMaximalTorus`.
  Let `F` be a nonarchimedean local field with valuation ring
  \(\mathcal O_F\) (`𝒪[F]`). Let `𝒟 : LocalFieldIntegralModel F D` be an integral
  model with `𝒟.group` reductive, and `t : T.toGrp ⟶ D` a maximal torus of the
  generic group. Let `𝒯 : LocalFieldIntegralModel F T.toGrp` be an integral
  model with `𝒯.group` reductive, and `φ : 𝒯.Hom 𝒟 t` a model morphism extending
  `t`. Then `φ.hom` is a closed subgroup (`IsClosedSubgroup`). It is also a
  maximal torus on every residue fibre (`IsFibrewiseMaximalTorus`), where
  `𝒯.group` is read as a commutative group scheme. The commutativity of
  `𝒯.group` is a typeclass argument `[IsCommMonObj 𝒯.group.X]`, which
  `IntegralModel.isCommMonObj_group` supplies because `T` is commutative.

## Mathematical content

This is the integral form of the statement that a torus in good position
lies in the reductive model as a maximal torus. The proof base-changes to
the valuation ring \(\mathcal O'\) (`fixedFieldIntegers F`) of the maximal
unramified extension \(F'\) (`inertiaFixedField F`) of `F`. That ring is a
Henselian discrete valuation ring with algebraically closed residue field, and
\(\mathcal O_F \to \mathcal O'\) is faithfully flat (`valuationInteger_fpqc`).

1. *The torus model is a relative torus.* `𝒯.group` is commutative and
   reductive, so it is a relative torus
   (`relativeTorus_of_commutative_reductive`). Over \(\mathcal O'\) it splits
   (`RelativeTorus.IsTorus.isSplitTorus_of_isSepClosed`).
2. *The generic torus stays maximal over \(F'\).* `D` is connected reductive,
   since it is the generic fibre of a reductive model. The centraliser of `t`
   is `t` itself (`maximalTorusCentralizer`), so the base change of `t` to
   \(F'\) is again a maximal torus
   (`isMaximalTorus_baseChange_of_torusCentralizer_eq`). Read through the
   generic isomorphisms, this is the generic fibre of the base-changed model
   morphism `φ.baseChangeCoefficients`.
3. *Closedness.* A splitting identifies the base-changed torus model with a
   split torus. `SplitTorusClosure.isClosedSubgroup_of_genericTorusMap` shows
   that a homomorphism from a split torus into an integral model over a
   noetherian domain is closed when its generic fibre is closed. This gives
   closedness over \(\mathcal O'\). Both group schemes are affine, so it
   descends to \(\mathcal O_F\) (`IsClosedSubgroup.of_baseChange_of_isAffine`).
4. *Fibrewise maximality.* Over \(F'\) the generic torus is split and maximal,
   hence a maximal split torus (`IsMaximalTorus.isMaximalSplitTorus`).
   `isMaximalTorus_specialFibre_of_generic` then gives maximality on the
   special fibre of the closed split torus over \(\mathcal O'\).
   `isMaximalTorus_closedPointFibre_of_residue` transfers it to the fibre at
   the closed point. `IsReductive.isMaximalTorus_residueFibre_of_closedFibre`
   propagates it to every fibre over the local base. Finally
   `IsFibrewiseMaximalTorus.of_baseChange` descends fibrewise maximality along
   the surjective base change \(\operatorname{Spec}\mathcal O' \to
   \operatorname{Spec}\mathcal O_F\).
