# Real embeddings of the CM Frobenius field

Let $S/K$ be the degree $n$ extension in `CMFrobeniusField`, with $K/E$ CM.
Given Harris signature charts and a CM section, `infiniteEmbedding` supplies an
injective map at each infinite place of $E$. It identifies the copies of $K$
and intertwines CM conjugation with the prescribed involution.

For a real embedding of $E$, choose the complex embedding of $K$ selected by
the section. Label the $n$ extensions to $S$ by the matrix indices. The map
from $\mathbb R\otimes_E S$ to $\mathbb C^n$ evaluates at these extensions.
Its surjectivity follows from the complex evaluation isomorphism
`embeddingEvaluationStatement` for $S/K$. Indeed, an element of $K$ with
nonreal image and the element $1$ span $\mathbb C$ over $\mathbb R$, as in
`RealMatrixChart`. This lifts the evaluation of each pure complex tensor to
an evaluation of a sum of two real tensors. Tensor induction then gives
surjectivity. Both sides have real dimension $2n$, so the map is injective.

Use these coordinates on the diagonal in the given chart. Every extension
intertwines CM conjugation with complex conjugation, and
`signatureAdjoint_diagonal` conjugates entries for either signature. Finally,
tensoring along the isomorphism of the real field with the completion transports
the map and both identities to the indicated place.
