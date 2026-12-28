# One local cap class for the special and generic support rows

This is a derived comparison for the specialization argument of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §7.4.7 and Proposition
7.7.4. It is conditional on a local model of the perverse columns and on
the listed geometric and action hypotheses.

Let $g:Y\to X$ come with fibre comparisons from $x,y$ to $o,t$,
respectively. For the ordinary degree $-1$ sheaf of $g^*H$,
`capClassTransport` carries a class from $x$ to $o$, applies the given
map of fibre functors from $o$ to $t$, and returns to $y$ by the inverse
comparison. If this map transports geometric germs and `HasCapLiftsAt`
holds at $o$, then `derivedCap.HasCapLiftsAt.common` lifts the first
value to a shifted unit morphism. Its value at $t$ is exactly the
transported class in local coordinates by the specialization clause
of the lifting hypothesis.

`HasIntermediateCaps.of_pull` assumes row coordinates at both original
points, generator lifts for both exterior actions, equivariant ambient
inclusions, support cap blocks and vanishing of the affine block on the
chosen generic row. Both fibre comparisons preserve tensors and the
second intertwines residue actions. On $Y$ assume the shifted columns
come from $K_i[n-i]$, where the $K_i$ form a column sum in a perverse
object with no boundary for the given intermediate extension. Its
restriction is lisse in cohomology on a regular irreducible open with
generic point over $t$ and the specified dimension and degree relation.

Use `exists_openComparison` to compare the open evaluation with the
stalk at $t$. `RespectsResidue.open_column` gives the residue test for
all columns with a single group homomorphism. For each class in the
space of allowed lifts, take the common representative above and form
`pullColumnEntry` for its cap generator. `HasColumnValues.of_pull`
computes this family at the generic point and in every special row,
reindexing the latter by negation from row number to ordinary degree.
`HasIntermediateCaps.of_columnMaps` supplies a linear section $\beta$
of the special quotient $q$ and the common intermediate extension for
the map $r\circ\mathrm{capClassTransport}\circ\beta$ into the generic
quotient. No splitting of the specialized Tate module is asserted here.
