# A double-coset criterion for the full Hecke corner

`Transport.HeckeCornerCriterionStatement` isolates the algebraic part of
`IwahoriHeckeCornerStatement` from the choice of a local field and chart.
It combines the presentation in `FacetIwahoriHecke`, the double-coset
elements of `HeckeAlgebra.Corner` and the index of `DoubleCosetMeasure`.

Let $K$ be compact open in a Hausdorff topological group $G$ equipped with
its Borel measurable space and a Haar measure $μ$. Relate elements of the
common Iwahori–Weyl group to lifts in $G$. Suppose that every element has
a lift, the identity lifts to the identity and products of lifts lift
products. All lifts of one element lie in one $K$ double coset, and every
point of $G$ lies in the double coset of a lift for a unique element.

Assume further that the double-coset index of each lift equals the wall
parameter of the corresponding motion, that these parameters multiply
when lengths add, and that the standard elements span the presented complex
algebra. For each simple reflection require that its lifts lie outside $K$
and that adjoining the double coset to $K$ gives a subgroup.

Then the complex algebra is isomorphic to the whole corner for $K$ and
$μ$, with each standard element sent to the indicator of the double coset
of any lift divided by $μ(K)$.
