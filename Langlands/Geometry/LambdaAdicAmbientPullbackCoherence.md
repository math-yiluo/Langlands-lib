# Identity and composition of the ambient λ-adic pullback map

The étale coefficient universe lift has a pullback comparison given by `sheafLiftComparison`. Its right mate is the identity on the common functor obtained by lifting coefficients and taking direct image. The direct image composition comparisons agree after changing coefficient universes, as both arise from the same composition of site pullbacks. The formulas for mates of pasted squares then give the composition equation for `sheafLiftComparison`.

The component of `integralLevelUpperStarIso` is the composite of the tail comparison and the image of the universe-lift comparison under `levelTail`. The functor associators in the definition contribute identity components. Pasting the two composition equations proves `integralLevelComparison_respectsComposition`.

The ambient laws `ambientPullbackMap_id` and `ambientPullbackMap_comp` now follow from the finite-level reduction. They apply to arbitrary towers of étale module sheaves, since the four factors of the ambient comparison are defined on that category.
