# Restricted tensors with one varying factor

`kpTraceEquivariantTensor` proves `KPTraceEquivariantTensorStatement`.
Let $q$ be a surjective homomorphism from a restricted product of groups
$G_w$ to $H$. Vary the factor at one index $i$ through a family $L$ indexed
by local Schwartz–Bruhat functions on $X$. Assume that this family satisfies
`KPTraceEquivariantFamily`, so that in particular every conjugation on $X$
acts through some conjugation on $G_i$. Suppose the resulting products have
continuous, compactly supported realizations on $H$ in the sense of
`kpTraceRestrictedFactors`. Then these realizations also satisfy
`KPTraceEquivariantFamily`.

This lemma is derived for the local trace distribution argument, where the
ambient map may be a covering product map with a nontrivial kernel. For any
representative $z$ above a given point of $H$, almost all factors are one.
Extracting the factor $L(f)(z_i)$ from the product leaves a multiplier
independent of $f$. This proves additivity and homogeneity. For conjugation
by $b$ in the varying coordinate take the image under $q$ of the family
with $b$ at $i$ and identity elsewhere. This leaves the multiplier unchanged
and conjugates $z_i$ by $b$. The calculation applies to any representative.

Two local constructions supply such families. `KPTraceEquivariantFamily.scale`
uses multiplication by a fixed complex number. `KPTraceEquivariantFamily.projected`
first takes the anti-genuine projection for a finite commutative coefficient
group mapped into the centre, then pulls back along a topological group
isomorphism and scales. The centrality assumption allows the projection to
commute with conjugation.
