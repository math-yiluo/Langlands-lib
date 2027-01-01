# Simple discriminant over finite extensions

In the prescription of jets in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.6.6, sections must exist over extensions of every sufficiently large degree. This module makes the passage to such sections for the discriminant of a cameral chart on a smooth proper curve over a finite field $k$. It assumes compatible section coordinates and `SimpleGeneric`, available from `fiberThreshold` under its degree and curve hypotheses.

`SimpleSections` tests the section attached to a vector under each embedding of its coefficient field in an algebraic closure of $k$. At each geometric point of the curve outside the marked support the discriminant must admit an arc of order less than two. The support includes all geometric points above the images of the marked discs.

`vector_extend` proves scalar extension in affine coordinates by computing each coordinate on pure tensors and extending by additivity. The underlying point in the parameter scheme stays fixed. Thus membership in `simpleParameters`, together with compatibility of the representations, gives `SimpleSections` by the field point criterion of `SimpleParameters`.

`SimpleGeneric.shrink` starts from any ambient open admitting a geometric solution with the prescribed jets. This open contains the generic point of the affine fibre by specialization. Intersecting with the open of `SimpleGeneric.open_simple` preserves this property and so still gives a geometric solution. A finite parameter giving the prescribed jets under all embeddings into the algebraic closure belongs to the fibre, as seen by using one embedding, the geometric jet equation and scalar extension. Consequently it satisfies `SimpleSections` whenever its image lies in the smaller open.

Finally `SimpleGeneric.sections_large` applies `LinearJetFiber.vectors_large` to the smaller open and uses the linear restriction equation to recover the jets under every embedding. This gives a solution in the original open with both the prescribed jets and `SimpleSections` for each finite extension whose degree is sufficiently large.
