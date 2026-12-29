# Composing paired transporters

`PairedTransportersMulStatement` concerns two charts with the same root index set $S$: $C$ for a tame grading over a local field $F$ and $E$ for a tame grading over a local field $L$, with the same residue field. Let $g$ and $g'$ be paired transporters from $C$ and $E$ (`Chart.PairedTransporters`). Let $h$ and $h'$ be paired transporters from the changed charts `C.rechart g` and `E.rechart g'`. The statement asserts that the products $hg$ and $h'g'$ are paired transporters from the original charts $C$ and $E$.

The statement assumes the prime and rank bound `WaldspurgerGood N (ringChar k)` and `finrank ℤ D.X ≤ N` used throughout the comparison. The argument sketched below does not use the bound in an essential way. It permits arguments that need $2$ to be invertible in the fields: when the character lattice has positive rank, `WaldspurgerGood` gives $N \ge 1$ and a residue characteristic at least $N + 2 \ge 3$.

## Mathematical content

The three conditions of `Chart.PairedTransporters` are checked for the products.

- Fixedness by the Galois group of the tame extension passes to products.
- For a Galois element $\sigma$ the coboundary of the product is
  $$(hg)^{-1}\sigma(hg) = g^{-1}\bigl(h^{-1}\sigma(h)\bigr)g\cdot g^{-1}\sigma(g).$$
  `Chart.rechart` keeps the reference pinning, the labelling and the root vectors and replaces the chart conjugator $C.g$ by $g\,C.g$. Hence the torus points of `C.rechart g` are the $g$-conjugates of those of $C$ (`Chart.rechart_point`). In the same way, a rank-one lift (`Chart.IsRootLift`) of the changed chart is the $g$-conjugate of a rank-one lift of $C$ with the same scalar. Conjugating the first factor by $g^{-1}$ therefore gives a torus point of $C$ times a word of rank-one lifts of $C$. The second factor already has this form.
- The product of the two factors is brought back to one torus point followed by one word with a single lift for each root. Two facts on root groups are used. A rank-one lift normalizes the chart torus and acts on it by the reflection of its root. Two lifts of the same root differ by a torus factor: the coroot evaluated at a ratio of their scalars. The same rearrangement is made on the side of $E$ with the same word of roots.
- The graded-term conditions for the new scalars and for the torus characters hold because the graded terms of products and quotients of elements of the tame fields are the products and quotients of the graded terms.

## Use

The statement composes a change of torus made inside the changed charts with the change that produced them. An example is a change to tori containing maximal split tori (`FacetMaxTorusStatement`) made after a change to an apartment through a given point.

This file states the assertion and does not prove it.
