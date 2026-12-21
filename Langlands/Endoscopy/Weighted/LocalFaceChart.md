# Face parabolics and restriction of heights

In the local weight of Halleck-Dubé §16.1 the chambers refining a face have
a common projection to the Levi of the face. This module derives the
rational-character identity underlying that projection. It also identifies
the characters on which a chamber height vanishes for a point in the radical
of another chamber.

`LocalLevi.FaceChart` records an embedded Levi and a local parabolic chart
presenting the centralizer and parabolic of a given cocharacter. For an
integral torus, `faceChart` constructs this data for every cocharacter,
including singular ones. The rational parabolic model supplies the groups.
The extension `modelVector` to the integral model gives the Iwasawa covering.

Write $M$ for the original Levi. Suppose the zero roots of the direction
contain those of $M$. The inclusion of centralizers gives the map
`fromLevi` from $M$ to the new Levi $L$. For each chamber $P$ refining the
face $W$, `height_restrict` proves

$$H_P(g)(\chi|_M)=H_W(g)(\chi)\qquad (\chi\in X^*(L)_F).$$

Indeed, factor $g=m n k$ at $P$. The cocharacter of $P$ factors through
$M$ and hence through the larger parabolic. Its radical lies in that
parabolic by inclusion. The lemma `height_unipotent_mul` therefore makes
the radical factor invisible to $H_W$. Both sides ignore the integral
factor and evaluate the same character valuation on $m$.

If $P,Q$ both refine $W$ and $g$ belongs to the radical of $Q$, the formula
for $Q$ gives $H_W(g)=0$. Using the formula for $P$ gives
`height_restrict_eq_zero`. No adjacency hypothesis is needed.
