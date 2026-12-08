# Restriction of the normalized cocycle

`RestrictedCocycleReduction` states that the full normalized cocycle implies the cleared cocycle on continuous parameter restrictions over both archimedean fields. The proof `restrictedCocycle_of_normalizedCocycle` uses the full cocycle of Mœglin–Waldspurger. [Mœglin–Waldspurger, §I.1 (1), p. 607](https://www.numdam.org/articles/10.24033/asens.1595/).

The three original denominators are nonzero on open dense sets after pullback. On their intersection, the restriction identities express each restricted numerator as the corresponding full value times the restricted denominator. The full values compose by the normalized cocycle, so the two sides of the cleared restricted identity agree on this intersection.

The proof transports an input vector to each exponent with the same compact restriction. Admissibility of the intermediate blocks gives the compact-chart continuity of the composite numerator through `MeromorphicFamily.differentiable_comp_chartNumerator`. Each scalar compact evaluation of the two cleared expressions therefore agrees everywhere by continuity. Injectivity of compact restriction recovers the identity on the induced module.
