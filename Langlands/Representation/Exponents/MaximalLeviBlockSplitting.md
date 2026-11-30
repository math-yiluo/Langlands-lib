# Projection onto the inertia block of an irreducible representation

Module
`Langlands.Representation.Exponents.MaximalLeviBlockSplitting`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

This module holds a supporting lemma for Renard, *Représentations des groupes réductifs
p-adiques* (2026), VII.1.3, Corollary (iii), printed p.226 / PDF p.232. The Corollary and
its proof (printed pp.226–227 / PDF pp.232–233) use the projection of `M(M)` onto
`M(M)_D`, that is, the splitting `X = X_D ⊕ X'` of a smooth representation of `M(F)`, for
the inertia class `D` of `ρ` (VI.3.3.1, printed p.145 / PDF p.151). Here `X_D` lies in the block `M(M)_D`, the full
subcategory of the representations all of whose irreducible subquotients are in `D`; it need
not be irreducible. The summand `X'` has no irreducible subquotient in `D`. The projection
onto `X_D` gives the hypothesis `hB1` of `leviInduction_essSurj_of_blockInputs` in
`MaximalLeviBlockEssSurj`.

The lemma is derived from the published theorem
`Langlands.CuspidalSupport.rationalCompactRestrictionInertiaDecomposition` (Renard VI.3.3.1,
from VI.3.2 (ii)–(iii)). It keeps that theorem's premise that the restriction of `ρ` to the
common norm kernel `⁰M` has compact smooth-dual coefficients. All three results below are
proved. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Setting

`M` is a group scheme over `Spec F`, with `F` a nonarchimedean local field. Its rational
points carry `rationalPointTopology F M.X`. For a Levi `l : M ⟶ P` this is, by definition, the
topology `leviPointTopology l hl` used in `MaximalLeviBlockStatements`. Representations live
in `SmoothRep.{0, uF, uV} ℂ (rationalPoints M)`.

"Unramified twist of `ρ` in the linear-equivalence form" means the predicate `IsTwist σ` of
`MaximalLeviBlockStatements`. There is an unramified character `ψ` of `M(F)` and a linear
equivalence `T : ρ ≃ₗ[ℂ] σ` with `ψ(m) • T (ρ m x) = σ m (T x)` for all `m` and `x`.

## Translation lemmas (section `Twist`, `M` with `[IsAffine M.X.left]`, `[LocallyOfFiniteType M.X.hom]`)

- `exists_unramifiedTwist_linearEquiv_of_isRationalInertiaRelated M h`: if
  `IsRationalInertiaRelated M ρ σ`, i.e. `σ ≅ rationalUnramifiedTwist M χ ρ` for some
  unramified `χ`, then `σ` is a twist of `ρ` in the linear-equivalence form, with `ψ = χ`.
  Proof: take the underlying linear equivalence of the inverse isomorphism. The intertwining
  identity for the twisted action is the required formula after `map_smul`.
- `isRationalInertiaRelated_of_unramifiedTwist_linearEquiv M h`: the converse. Proof: `T` is
  an intertwiner `rationalUnramifiedTwist M ψ ρ → σ` (the same computation in the other
  direction). It is bijective, so `SmoothRep.mkIso` gives the isomorphism.

## Main theorem

`exists_unramifiedTwistBlock_projection_of_compactRestriction M hM`. Hypotheses:

- `M` is connected reductive (`hM : IsConnectedReductive M`);
- the instances `LocallyCompactSpace`, `NonarchimedeanGroup` and `T2Space` on
  `rationalPoints M`;
- `ρ` is irreducible;
- `HasCompactSmoothDualCoefficients` holds for the restriction of `ρ` to
  `Plancherel.rationalCommonNormKernel M`.

Conclusion: for every smooth `Z` of `M(F)` there are `X` and `π : Z ⟶ X` such that

1. every irreducible subquotient of `X` is an unramified twist of `ρ` (linear-equivalence form);
2. `π` is surjective;
3. no irreducible subquotient of `SmoothRep.kernel π` is an unramified twist of `ρ`.

Proof. `rationalCompactRestrictionInertiaDecomposition` gives a binary coproduct
`Z = Y true ⊕ Y false` with injections `inj`. The irreducible subquotients of `Y true` are
inertia-related to `ρ`, and those of `Y false` are not. Take `X = Y true` and let `π` be the
retraction `Renard.boolCofanRetraction hc true`, which is surjective by
`SmoothRep.boolCofanRetraction_surjective`. Point 1 is the first translation lemma. For point 3,
`Renard.boolCofan_id_eq` gives `z = inj true (π z) + inj false (π_false z)`. So on `kernel π`
the map `kernelι π ≫ π_false` is injective. Hence `kernel π` is a subrepresentation of
`Y false`, and a twist of `ρ` that is a subquotient of `kernel π` is a subquotient of `Y false`
(`smoothSubquotientTransitivity`). The second translation lemma then contradicts the
decomposition.

## Use in the target

In `MaximalLeviBlockStatements`, `M` is the Levi, and `hl.isConnectedReductive` supplies `hM`.
The compactness premise is Renard VI.2.1 (a) ⇒ (c) for the supercuspidal `ρ`. The published
`compactRestriction_of_isSupercuspidal` (module `RepresentedCompactRestrictionSupercuspidal`)
proves it from `ParabolicDynamicStatement`, `StandardCocharacterStatement`,
`RelativeRootSystemStatement` and `JointSpecialCompactBasisExistenceStatement`. The first three
are proved in the Library (`parabolicDynamic`, `standardCocharacter`, `relativeRootSystem`).
The Library proves the fourth as `jointSpecialCompactBasisExistence`. The `T2Space` instance and
the universe instantiation `uV := max u v` are supplied in the module
`MaximalLeviBlockAssembly` (`leviTwistBlock_projection_of_isSupercuspidal` and its use in
`maximalLeviBlock_essSurj`).
