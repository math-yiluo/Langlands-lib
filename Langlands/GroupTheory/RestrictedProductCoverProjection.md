# Local homeomorphisms of restricted products

Componentwise embeddings on sets \(U_i\) give a homeomorphism from
the restricted product box on the \(U_i\) to the box on their images.
This requires \(U_i\subseteq A_i\) outside a finite set and
\(\varphi_i(U_i)\subseteq B_i\) outside a finite set, where \(A_i\)
and \(B_i\) are the source and target levels.
This is the product of the local homeomorphisms onto the images,
expressed in the coordinate box charts.

Suppose the local maps are local homeomorphisms and carry their
levels bijectively onto the target levels at all but finitely many
places, with open source levels there. At a point of the restricted
product, use the full level as a chart wherever both the level
condition and membership hold. Use a local chart at the given
coordinate at the remaining places. The two boxes are open, and
the homeomorphism between them gives a local homeomorphism of the
restricted product map.

This applies to the componentwise projection in the restricted
product of local covers used by Kazhdan and Patterson, *Metaplectic
forms*, §0.2, printed pp. 49–50 (PDF pp. 16–17). The topology is
the restricted product topology of
`Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace`.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
