# Geometric point after both enlargements

In the comparison of Mœglin–Waldspurger I.6.3(13), `fullGeom` adds the
[signed coordinates](SignedEnlargement.md) outside the support to the
complex already obtained by [reduction](DiagramReduction.md) on the
support. `fullPoint` has degree-one component $((v,1),1)$. Its cochain
has three components. The original cochain is multiplied by the
[full inversion product](DiagramFullProduct.md), and the next two
components are the right terms of the respective triangular actions
applied to $v$ and $(v,1)$.

Assume the dual representative is a cycle and the original geometric
representative is a cycle with locally constant cochain. Also assume the
signed denominator conditions and the norm root values at $v$.
`inner_cycle` restricts these data to the parameter support. For the
second lift `geomLift` uses the opposite values supplied by the
[semisimple lift](DiagramOuterLift.md), extended through the first
enlargement.

Here are the regularity checks. The inversion set is locally constant
since the embeddings are finite in number and each image field has open
fixer. Thus the full product is locally constant. The middle coordinate
is unchanged, so its regularity follows from the first reduction. For
the last coordinate the cycle equation and triviality of the roots on
the differential give constant root values under transport of the
point. Only the inversion set therefore affects this coordinate.

`fullPoint_mul` combines the two products in the original torus using
`full_product`. The inversion in the second enlargement has trivial
middle coordinate. Applying the formula for a signed point lift gives
`geomLift_eq`, so the lifted cycle is exactly `fullPoint`.
