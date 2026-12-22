# Simple transitivity from the band on the regular locus

This is a step in the use of the regular gerbe in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.15, p. 84. It explains the
simple transitivity needed to describe the pairs on the complement
of the discs by their relative frames.

Let $E$ be a stabilizer evaluation for the invariant map $\chi$ and
commutative group $J$. Assume `IsRegularOn` for an open $U$ in the scheme
of fields. Take a Higgs pair $P$ over a parameter $a$. Given two points
$p,q$ of the bundle on a common test, with the same field in $U$, the
unique structure group element carrying $p$ to $q$ stabilizes the field
by equivariance. The band identification lifts it uniquely to $J$ at
the prescribed parameter. Pulling the element back to $J_a$ and taking
its inverse gives the translator for the auxiliary action, in the left
torsor convention. The two uniqueness properties give uniqueness of
this translator (`HiggsFiber.existsUnique_translate`).

Suppose $\chi^{-1}(rs)\subseteq U$ for an open $rs$ of characteristic
values, and let $i$ be any map to the curve family such that $a\circ i$
has image in $rs$. The parameter equation then puts every field from a
test over the source of $i$ in $U$. Transferring the preceding calculation
through the pullback point equivalences proves `regularOver_of_band`.
`HiggsFiber.regularFrameAction` combines this with the restricted action
and its compatibility with the structure group and field.
