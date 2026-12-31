# Corrected values at strongly regular reference pairs

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §4.4, Proposition 4.4.1, compares the corrected factors with the quasi-split ones at a related rational pair. Here the local independence result in `IntrinsicIndependenceProof` lets us make the comparison for every value satisfying the rigid factor predicate.

Fix a common global lift, a matched pair of tori and a factor input at a place. `FactorInput.Pinning` realizes the adjusted local datum on the two dual pinnings with the refinement attached to the chosen local factorization. The central semisimplicity required to form that datum follows from the global dual model by two Weil pullbacks. `FactorInput.Stable` requires the quasi-split factor to obey the stable-conjugacy law for this refinement.

`FactorInput.strongMatch` uses the two geometric centralizer bounds and a reference lift. Scalar extension of the centralizer identities gives both local centralizers. The inverse of the completed conjugator carries the inverse image of the inner point back to the original torus. These witnesses give a strong local match.

Under the pinning and stability hypotheses, `FactorInput.corrected_eq` compares any rigid value with the one computed from the reference lift by applying `rigidFactorIntrinsicIndependence`. Multiplication by the correction gives the claimed equality. `FactorInput.corrected_congr` applies this twice and uses `correctedReferenceValue_congr`. The local adjustments, factorizations and witnesses of the two rigid values can differ. The quasi-split factor and the global lift stay fixed.
