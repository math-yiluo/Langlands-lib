# Completion of the decomposition field at a place

`placeCompletion` proves `PlaceCompletionStatement`. The proof first embeds
the fraction field \(K\) densely in a Laurent series field at \(p\), using
`exists_laurent_embedding_at_place`. The extension property of
`closureValuation` transports the valuation bounds on \(R\) to the Laurent
series field's separable closure \(L\). Then
`exists_separableClosure_equiv_at_place` gives an embedding from \(\Omega\)
into \(L\) with the prescribed center \(Q\).

`exists_place_completion_galois` gives the dense embedding of the
decomposition field into the Laurent series field and the Krull
homeomorphism given by restriction. `exists_place_completion_residueEquiv`
gives the comparison on inertia along that restriction and the isomorphism
from \(B/Q\) to the residue field of \(L\). Compose this isomorphism with
`residueClosureEquiv`. On an integral representative, apply
`absoluteResidueHom_residue` and the intertwining identity of the
embeddings to identify the actions.

This supplies the equal-characteristic completion, decomposition and
residue comparisons of Serre, *Local Fields*, I §7 and II §§2–4. The
Lean proof uses the closed image of restriction and its fixed field for
the decomposition comparison.
