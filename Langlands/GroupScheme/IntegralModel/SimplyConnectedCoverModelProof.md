# Reductive models of the simply connected derived cover and of a maximal torus in it

This module proves `Langlands.GroupScheme.SimplyConnectedCoverModelStatement`,
stated in `Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModel`. That
statement is the integral content of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4, pp. 144 and 146. Take a
nonarchimedean local field `F` with valuation ring \(\mathcal O_F\), a group
`D` over `F` with a reductive model `𝒟`, and a maximal torus `T` of `D` with a
reductive model mapping to `𝒟`. Let `π : D_sc ⟶ D_der` be the simply connected
cover of the derived group. Then `D_sc` has a reductive model `𝒮` mapping to
`𝒟`, whose integral points are the preimage of those of `𝒟`. It also has a
maximal torus `T'` over `T` with a reductive model mapping to `𝒮`.

## Main result

`Langlands.GroupScheme.simplyConnectedCoverModel :
SimplyConnectedCoverModelStatement.{u}`.

## Proof

The proof composes two results.

- `Langlands.GroupScheme.simplyConnectedCoverModel_of_strictlyHenselianSimplyConnectedCentralCover`
  (module `Langlands.GroupScheme.IntegralModel.LocalSimplyConnectedCover`)
  derives the target from the proposition
  `Langlands.GroupScheme.StrictlyHenselianSimplyConnectedCentralCover`. That
  proposition says: every reductive group scheme with semisimple geometric
  fibres over a Henselian local ring with separably closed residue field has a
  central isogeny from a reductive group scheme with simply connected geometric
  fibres.
- `Langlands.GroupScheme.exists_simplyConnectedCentralCover_of_strictlyHenselian`
  (module
  `Langlands.GroupScheme.Reductive.StrictlyHenselianSimplyConnectedCover`)
  proves exactly this existence for every such local ring `A`. The Lean proof
  passes it to the first result as the function
  `fun A _ _ _ G hG hss => exists_simplyConnectedCentralCover_of_strictlyHenselian A G hG hss`.

## The route through the supporting modules

1. *Simply connected covers of split groups.*
   `Langlands.GroupScheme.Reductive.PinnedSimplyConnectedCover` proves
   `AffinePinnedModel.exists_simplyConnectedCentralCover`. Take a group with
   semisimple geometric fibres, presented by a pinned affine model over a
   ring. The cover is the integral Chevalley group of its simply connected
   root datum, extended to the base. The central isogeny comes from the
   Isogeny Theorem (Conrad, *Reductive group schemes*, Panoramas et Synthèses
   42–43 (2014), Theorem 6.1.16). This is the split case of Conrad,
   Exercise 6.5.2(i).
2. *Strictly Henselian bases.*
   `Langlands.GroupScheme.Reductive.StrictlyHenselianSimplyConnectedCover`
   splits a reductive group over a strictly Henselian local ring. An étale
   pinned chart through the closed point is surjective, so Hensel's lemma gives
   it a section. Step 1 then applies to the pulled-back pinned model.
3. *Unramified descent.*
   `Langlands.GroupScheme.IntegralModel.LocalSimplyConnectedCover` applies
   step 2 over the valuation ring \(\breve{\mathcal O}\) =
   `fixedFieldIntegers F` of the maximal unramified extension. That ring is
   Henselian (`fixedFieldIntegersIsHenselian`) with separably closed residue
   field (`fixedField_residueSepClosed`). The cover over
   \(\breve{\mathcal O}\) is identified generically with the base change of
   the given generic cover. Its integral points are the preimage of those of
   the base change of the group, so they are stable under the Galois group of
   the maximal unramified extension. Unramified descent of smooth integral
   models and of their homomorphisms (Kaletha–Prasad, *Bruhat–Tits Theory: A
   New Approach*, 2023, Section 2.10) brings the cover and its central isogeny
   down to \(\mathcal O_F\). This proves
   `Langlands.GroupScheme.LocalSimplyConnectedCentralCover`.
4. *The models of the cover and of the torus.*
   `Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverTorusModelReduction`
   proves
   `simplyConnectedCoverModel_of_localSimplyConnectedCentralCover`. It takes
   the derived group of `𝒟` over \(\mathcal O_F\) (Conrad, Theorem 5.3.1) and
   its simply connected central cover from step 3 as the model `𝒮`. The
   integral points of `𝒮` are the full preimage because the model morphism
   `𝒮 ⟶ 𝒟` is finite followed by a closed immersion, hence universally closed
   (`IntegralModel.Hom.comap_integralPoints_of_universallyClosed`). For the
   torus, the module
   `Langlands.GroupScheme.IntegralModel.TorusModelFibrewiseMaximal` shows that
   the given torus model maps to `𝒟` as a closed subgroup that is a maximal
   torus in every fibre. Its intersection with the derived group is a relative
   torus that is maximal in every fibre of the derived group. The preimage of
   that intersection in `𝒮` is again a relative torus, maximal in every fibre
   (Conrad, Corollary 3.3.5). Its generic fibre `T'` is a maximal torus of
   `D_sc` lying over `T`, and the preimage itself is a reductive model of
   `T'` mapping to `𝒮`.

The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
