# Fixed stack mass and twists on the coarse scheme

The proof of [`DMComparisonStatement`](DMComparison.md) applies the
[transporter mass formula](Transporter.md) to the given weak action in
each degree. Write $C$ for the category acted on, $e$ for its equivalence
with $D(\bar k)$ and $P=G(\bar k)$. We use the class map
\[
  c\colon C\longrightarrow X(\bar k),\qquad x\longmapsto \pi([e(x)])
\]
on objects. This lets the mass formula account for all the arrows over a
coarse twist, even when that twist has several isomorphism classes above it.

## Classes and automorphisms

`class_iso` uses `classOf_eq_iff` to show that isomorphic objects have
identical images. The [geometric condition on the coarse map](../../AlgebraicGeometry/Stacks/CoarseSpace.md)
gives a bijection on classes over $\bar k$. For surjectivity of $c$,
`class_map` chooses a representative $y$ of the class over a given point.
Its image under the inverse equivalence maps to that point by the counit
isomorphism. Conversely, equality of two points implies equality of the
classes by injectivity, so there is an isomorphism between the images
under $e$. Full faithfulness lifts it to $C$.

Since $D(\bar k)$ is a groupoid and $e$ reflects isomorphisms, $C$ is a
groupoid. By [geometric inertia](../../AlgebraicGeometry/Stacks/GeometricInertia.md),
the Deligne–Mumford and quasi-compact diagonal hypotheses make the arrows
from $e(x)$ to itself a finite set. Faithfulness embeds the automorphisms
of $x$ into that set.

## Frobenius and weights

Let $\sigma$ and $\tau$ denote geometric Frobenius on $P$ and $X(\bar k)$.
Translation compatibility of $c$ is part of `GeometricStackAction`. For the
fibre functor $F_n$ in degree $n$, `restriction` identifies $e(F_n x)$
with the pullback of $e(x)$ along the spectrum of the $n$-th power of
field Frobenius. By `class_iso` this identification preserves the point.
`class_frobenius` applies naturality of $\pi$ to the same map of test
schemes. On the scheme side this gives precomposition, which
[`LatticeQuotient.frob_iter`](LatticeGroupExistence/Cycles.md) identifies
with iteration of the point permutation. Thus $c(F_n x)=\tau^n c(x)$.

With `degreeAction` giving compatibility of $\sigma^n$ and $\tau^n$,
the transporter mass formula now takes finiteness of `DegreeTwists` to
finiteness of the fixed stack groupoid. For any character over a field of
characteristic zero invariant under $\sigma$, `invariantPower` supplies
invariance under $\sigma^n$. The resulting weights on both sides evaluate
the same character at the label $p$ of the fixed structure. The formula
therefore gives the required equality of weighted cardinalities with their
respective automorphism denominators.
