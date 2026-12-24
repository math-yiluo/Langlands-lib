# Splitting the inversion space of a product

Let $a:P\to Q$, $b:Q\to S$ and $c:P\to S$ be Weyl lifts with product
data $p$. Thus the representative for $c$ can differ from $ba$ by a
right factor in the zero Levi of $P$. Assume `a.NoCancellation b`.
Writing $V_w$ for `w.reverseSpace`, `p.inversionSum` is the continuous
linear equivalence

$$V_a\times V_b\longrightarrow V_c,\qquad (X,Y)\longmapsto
  \operatorname{Ad}(b)X+Y.$$

This is an internal Lie algebra consequence of the root description
`reverseSpace_eq_biSup` and the representative identity `Product.split_eq`.
In particular the zero Levi discrepancy acts trivially on the split
part. For a root in $V_b$, the negative of its pullback belongs to the
inversion set of $b$, so no cancellation puts the root in $V_c$. For a
root in $V_a$, its transport by $b$ must be positive, since otherwise
no cancellation contradicts its sign at the transported regular element
of $P$. Hence it also contributes to $V_c$.

Conversely, the sign of a root of $V_c$ in the intermediate chamber
places it in $V_b$ or gives a root in $V_a$ after pulling back. Transport
of root spaces proves surjectivity. The first summand lies in the
forward space of $b$, disjoint from $V_b$, proving injectivity.
Finally `inversionSum_split` intertwines the split action in $S$ with
the two actions on the factors, by the split conjugation formula for $b$.
