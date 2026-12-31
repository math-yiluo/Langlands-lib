# The geometric component map

James Arthur, *A stable trace formula II. Global descent formulas*, §3, pp. 40–41, Proposition 3.1(iii), compares automorphism groups using Weyl groups. This module supplies the surjection in the geometric component calculation on a common torus.

Work with `c : MatchedPair M h` and a connected reductive ambient group. The given inclusion of the original centralizer represents the full point centralizer and its source is connected reductive. Over the algebraic closure, evaluate the shared torus section in the ambient endoscopic group by the upper torus match. `geometricCentralizer` denotes its full centralizer. `geometricComponents` is the group of points of that centralizer over the algebraic closure modulo the points of its identity component. No rationality of the chosen geometric torus identification is required.

`MatchesComponent` relates an element of the original centralizer Weyl group to a component by the existence of a common torus action. The action on the dual torus is pullback by the inverse automorphism. On the endoscopic side the action is conjugation by a normalizer representing that component.

* `normalizer_lift` uses representability and cancellation along the subgroup inclusion. A normalizer lifts exactly when it fixes the section. Applied after base change, this proves `EllipticPresentation.weyl_iff` using the dual model of the original centralizer.
* `matches_iff` identifies the domain with `c.intersection`. The inner Weyl test gives an endoscopic normalizer and the original centralizer condition makes it fix the section. Conversely a component representative supplies the inner Weyl test.
* `matches_exists` starts with a normalizer in any geometric component. Its dual action belongs to the ambient dual group by the inclusion of the endoscopic dual. The fixed section then puts the action in the original centralizer Weyl group.
* The action of a Weyl element determines the torus automorphism and hence the component by `ComponentAction.component_unique`. Thus `componentMap` is independent of representatives. Composition of actions proves multiplicativity, and `componentMap_surjective` follows from the preceding existence result.

This calculation precedes identification of the kernel and passage to Galois invariants.
