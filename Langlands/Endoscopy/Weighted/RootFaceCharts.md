# The two charts refining a root face

Let $S$ be the base Levi roots and $i$ a root outside $S$. Write $L$
for the smallest invariant Levi containing $S$ and $i$. A
`LocalLevi.RootFace` consists of a rational cocharacter cutting out
$L$ together with two charts refining its parabolic, ordered so that
the first evaluates positively on $i$ and the second negatively.
The lemmas `exists_rootFace` and `RootFace.dichotomy` give existence
and show that these two charts exhaust the refinements.

For existence, take a face direction $m$ with zero set $L$ and two
chart directions $d$ of opposite signs on $i$, using
`exists_signed_charts`. For each of them, `Facet.refineDirection`
forms $Nm+d$, with $N$ larger than every absolute root evaluation of
$d$. Its signs off $L$ agree with $m$, and on $L$ they agree with $d$.
Thus the zero set is $S$. Realize the invariant form by a rational
cocharacter and use `exists_chart` and `parabolic_le_iff` to obtain
the desired refining chart.

For uniqueness at a fixed sign, let $a,b$ be two refining chart
directions with this sign and put $a_j=a(\alpha_j)$ and
$b_j=b(\alpha_j)$. The invariant direction $a_i b-b_i a$ vanishes on
$S$ and $i$, hence on $L$ by the definition of invariant closure.
Thus $a_i b_j=b_i a_j$ on $L$, so $a_j$ and $b_j$ have the same sign
there. Off $L$, refinement forces both signs to agree with the face
direction, by testing each root and its negative. The parabolic
inclusion criterion now gives equality in both directions. The
distinctness of the indexed parabolics identifies the charts.
