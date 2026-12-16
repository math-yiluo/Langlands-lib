# Extending a conjugacy of compact parts

Let $\mathfrak b$ and $\mathfrak h$ be theta-stable Cartans. Suppose an
adjoint action by $j\in K$ carries the compact part of $\mathfrak b$
into $\mathfrak h$, and that every vector of the compact part of
$\mathfrak h$ comes from $\mathfrak b$ under this action.
`exists_conjSubalgebra_eq_of_compact_parts` gives a compact conjugator of
the two Cartans agreeing with $j$ on the compact part of $\mathfrak b$.

The proof adapts the maximum argument of `CompactCartanConjugacy` to a
compact centralizer. For any set $S$ of Lie algebra vectors,
`compactFixingSet` consists of elements of $K$ fixing $S$ pointwise.
This is compact by continuity of the adjoint action. For $X,D$ in
$\mathfrak p$ centralizing $S$, maximize the involution trace pairing of
$Y=\operatorname{Ad}(k)X$ with $D$ over this set. The bracket $Z=[Y,D]$
lies in $\mathfrak k$ and centralizes $S$ by the Jacobi identity. Hence
$\exp(tZ)k$ stays in the set. Differentiation at zero gives a vanishing
pairing of $[Z,Y]$ with $D$. Since $Y$ is symmetric, the adjointness
identity turns this into a zero squared norm for $Z$. This proves
`exists_commuting_compact_adjoint`.

Take regular elements in both Cartans and decompose each into compact and
split parts. With $S=\mathfrak h\cap\mathfrak k$, the transported first
split part and the second split part both centralize $S$. The preceding
argument makes them commute without disturbing the compact parts. The
resulting two regular elements commute, so the kernel description of
their centralizers and equality of Cartan dimensions give the desired
conjugacy.
