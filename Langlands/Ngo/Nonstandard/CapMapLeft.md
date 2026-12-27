# Exact left derived functors and the cross product

This is a comparison for the cohomology pairing used to pull back the cap action of Ngô, §§7.4.6–7.4.9 and Proposition 7.7.4. The formulation in terms of cochain models is derived here.

Let $F$ be additive and exact. `CapDerived.leftModel` identifies the left derived functor applied to a localized cochain complex with the localization of its termwise image. Its component agrees with the counit on the homotopy class of that complex. `left_comparesHomology` verifies compatibility with the canonical homology comparison by expanding the comparison for an exact functor and cancelling the inverse isomorphisms.

`left_map_product` also assumes strong monoidal structures on $F$ and its left derived functor, preservation of the coproducts used in the cochain tensor, and the displayed counit square on homotopy classes of cochain models. Under the ambient hypotheses for the derived tensor product, these suffice for transport of the cross product in any two degrees. The proof identifies the localization tensor comparison with the one through the homotopy category. It then cancels the inverse tensor comparison of the derived functor, uses the counit square and applies `CapDerived.map_product`.
