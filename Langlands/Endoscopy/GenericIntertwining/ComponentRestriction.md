# Restriction from the full to the special orthogonal group

This module proves the algebraic restriction step of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Lemma 2.1.1, p. 34. The dimension statements take
connected Whittaker uniqueness as an explicit input. All functionals
are algebraic.

`Reflection H ε` records that $\epsilon$ is an involution outside $H$
and that left multiplication by $\epsilon$ carries the other component
into $H$. For an irreducible complex representation $\rho$ of $G$ and any
nonzero proper $H$-subrepresentation $W$, `Reflection.pieces` gives the
bijective linear map
\[
  W\times W\longrightarrow V,\qquad (a,b)\longmapsto a+\rho(\epsilon)b.
\]
Indeed, the sum and intersection of $W$ and $\rho(\epsilon)W$ are invariant
under $H$ and $\epsilon$, hence under $G$. The sum contains $W$ and the
intersection lies in $W$, so irreducibility makes the sum all of $V$
and the intersection zero. In `Reflection.irreducible` the projection onto
the first coordinate fixes $W$ and annihilates all its translates by
elements outside $H$. The criterion `BaseChange.isIrreducible_of_cut`
therefore gives irreducibility of $W$.

For `EvenOrthogonal.full m d` over a field of characteristic zero, the
determinant fibres give `evenReflection` with subgroup `special m d`.
The unipotent subgroup lies in this kernel and `evenWhittaker` gives
preservation of its character by the reflection. In particular, for an
irreducible generic representation every nonzero proper subrepresentation
of the restriction is irreducible and generic by `even_summand`. If the
restriction is reducible, `even_two` selects such a summand, uses
`Outer.AtMostOne` on the irreducible summands of the restriction and
applies `Component.finrank` to obtain dimension two. If uniqueness holds on
the whole restriction, as in the irreducible restriction case, `even_one`
uses equality of the two functional spaces to obtain dimension one.
