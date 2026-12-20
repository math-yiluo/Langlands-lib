# The two parabolic presentations at the last GL block

The transitivity argument in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets*, §6.2, pp. 104–105,
separates one GL factor from a parabolic. `LeviCutStatement` isolates the
parameter calculation behind this step for the presentations in
`Classification.LocalIntertwining`.

Write the ordered list of $n+2$ GL blocks of a presentation of $x$ as
$(f_0,\ldots,f_n,f_{n+1})$ and its residual key as $z$. Suppose there is
a key $y$ in the family of $x$ whose parameter has the blocks of $z$ plus
two copies of each of $f_0,\ldots,f_n$, counted with multiplicity. The
predicates for good type are required to agree on every block between
$z$ and $y$ and between $y$ and $x$. Then

* the standard degrees increase strictly from $z$ to $y$ to $x$,
* $y$ has a presentation over $z$ with the first $n+1$ GL blocks in order,
* $x$ has a presentation over $y$ with just $f_{n+1}$.

`HasLevi` asserts existence of a `PacketTable.Presentation` with the stated
residual key, number of factors and GL labels after transport by the count
equality. Thus the two presentations include identifications of good
occurrences, even for repeated labels. No agreement between the chosen
occurrence bijections and the original one is asserted. Existence of the
intermediate key and comparisons of induced representations are separate
inputs to an application of this calculation.
