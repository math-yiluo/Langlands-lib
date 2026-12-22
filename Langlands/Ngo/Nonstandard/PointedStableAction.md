# From the pointed component action to stable summands

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§5.5.1–4 and 6.2.1, uses the component sheaf on a pointed chart to obtain an action of the cocharacter lattice on perverse cohomology. Here the chart $X$ is defined over a finite field. It is separated and of finite type, and the coefficient prime differs from the characteristic.

`PointedAction` takes an arithmetic complex and, in each perverse degree, an action of the global sections of a [geometric component sheaf](../Hitchin/ComponentSheaves.md) on the geometric pullback of the perverse cohomology. The sheaf is presented on the geometric fibre of $X$ by relations $N$ in the lattice $M$. The geometry providing this action, including the homotopy lemma and the identification of the sheaf, is an input.

## Passing to a finite group

Evaluate a map out of a constant sheaf at the identity étale test on the section of a constant representative. This gives `componentSection`, which commutes with changes of representatives by naturality of the sheafification map. For the projection from $M$ this gives `PointedAction.lattice`. A [factorization through the constant finite group](ComponentExponent.md) $M/nM$ likewise gives `PointedAction.reduced`, a [finite action on perverse cohomology](StableDirectImage.md). By compatibility of the projection, each $m$ and its residue class act identically (`reduced_mk`).

`stable_iff` tests the two [invariant projector identities](StableGrading.md) on arbitrary maps into the geometric complex. Invariance under every cocharacter is equivalent to invariance under the finite group by surjectivity of reduction. Thus the same arithmetic retracts work for both actions, and the criterion on the lattice is independent of the positive exponent used.

## Frobenius and arithmetic summands

`LatticeFrobenius` asks that the derived Weil structure transport the action of $m$ to that of $e(m)$, where $e$ is an automorphism of the lattice. Since $e$ preserves $nM$, it induces a permutation of the finite quotient. Lift a class to a representative and use `reduced_mk` twice to obtain `normalizes`. The [Frobenius descent theorem](WeilStableProjector.md) now gives `exists_stable`.

Finally, `stable_of_strata` applies this construction to the full component sheaf on a monotone stratification with vanishing monodromy invariants. The ambient group order supplies the positive exponent. Returning to the lattice gives an arithmetic summand in every degree satisfying the invariant property for all cocharacters. Descent between pointed charts and the unpointed base is a separate question.
