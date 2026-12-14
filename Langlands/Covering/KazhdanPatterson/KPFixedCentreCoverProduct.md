# Products of tests on the adelic cover

`kpTraceCoverRestriction` pulls an adelic central character $\eta$ back to each local centre via the local embedding. The embedding takes central elements to central elements by `RestrictedProductCocycleData.localEmbedding_mem_center`.

`exists_kpTraceCoverProduct` concerns a positive rank adelic cover with rational splitting over a number field and finite coefficient group of exponent dividing $n$. The local covers are topological groups with projections that are local homeomorphisms, and the lifted levels are open almost everywhere. Assume a nonzero finite right invariant measure on the automorphic quotient. Take a continuous adelic central character trivial on the intersection with the automorphic subgroup and restricting on the coefficients to the specified faithful character $\varepsilon$.

Given `IsKPRestrictedTest` for the local restrictions of this character and the lifted levels, the theorem supplies a `KPTraceCentralTest` on the quotient by the lifted split centre for any chosen Haar measure on its centre. Its character pulls back to $\eta$. Its compact test transforms by $\varepsilon^{-1}$ and vanishes wherever the full average vanishes. The full average satisfies `KPTraceCoverData.IsCoverProduct` for the given local factors.

## Proof

The composite of `coverMap` and the split quotient map is a quotient map. To verify the hypothesis on central tuples in `IsKPTestQuotient`, first use `kpTraceSplit_center_iff` to recover centrality before dividing by the split centre. For a tuple $g$ and an element $x$ inserted at $i$, remove the $i$-th coordinate of $g$. The remaining tuple commutes with the inserted element. Cancelling its image shows that $xg_i$ and $g_ix$ have the same image under the injective local embedding.

`kpTraceSplit_character` gives the character on the split quotient with exactly the required restrictions. Apply `IsKPTestQuotient.descend` to the product. The reduction of central elements to a compact set modulo the rational centre follows from `kpTrace_split_center_compact`. Hence `IsKPFullTest.realize` applies with the finite coefficient group. The resulting transformation law is anti-genuineness, and the product identity follows from `IsKPRestrictedTest.product`.
