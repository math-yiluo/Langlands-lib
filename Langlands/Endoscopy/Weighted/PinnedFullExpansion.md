# Full matching and stable subtraction at a regular argument

`FullExpansion.identity` is a conditional group reduction with the two Lie equations in the original field. It follows the descent, stable subtraction and inverse convention of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.3–5.4 and 6.3, with the group measures of §§2.8 and 4.4.

## Geometric hypotheses

The main argument and the central translates at the nodes of the stable tower have `FullTwists` and `Hyperspecial` data. These include the actual ambient integral formulas, pinning reductions, the ordinary origins with Kostant data at contributing faces, inverse lattice labels and vertex charts. For each auxiliary argument a height fibre singles out its translate. `FullLift.coeff` identifies the translated finite coefficient row with the original row of the lift multiplied by the central character.

The comparison from group to Lie parameters is by maps of centers. Each auxiliary group has a `TrivialLiftRow` for the given tower. `FullLift.row` transports this to the Lie data, preserving the base and all proper indices. At a repeated lift, `ProductLink` compares the inner Levi indices and determinants and supplies the product measure and vertex data for the stable Lie evaluations. The positive subgroup masses on the original arguments agree. Their covering factors may differ.

## Reduction

`FullLift.raw` resolves the central average on the specified single cell. The inverse character in the average cancels the character in `coeff`. The hyperspecial transfer calculation gives the lifted ordinary Lie sum with its own positive factor.

`Standard` requires the standard Lie equation on the contributing barred rows of the main datum and of every auxiliary datum. `Paired` requires the nonstandard equation for their induced pairs. `stable` needs only the auxiliary equations. It distributes the factors over the Lie expansions and applies `stableLiftDescent`. The mean product measures give the `HaarLink` identifying each proper term with the base term of its child. The corresponding root identification computes the stable group value. Finally `identity` uses the main Lie equations and the elliptic equivalence and coefficient formula of `CenterTransport`. This proves equality of the original endoscopic and transferred sums.

## Specialization from Laurent series

`Models` supplies `CompactLieData.LocalModels` through one rank bound \(N\) on the main datum and at every node. These require the twisted and barred rank bounds, residue prime coprime to each splitting group order, lattice compatibility and the standard and paired local models. `Models.specialize` applies `standard_of_laurent`, `paired_of_laurent` and `LocalModels.specialize` at all these data. `Models.identity` then gives the same group equality from `StandardLaurentInput` and `PairedLaurentInput`. This second route also takes weighted facet independence, \(p>2\) and `WaldspurgerGood N p`. These hypotheses concern the specialization. The direct reduction uses primality of the residue characteristic from finiteness of the residue field.
