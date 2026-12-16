# Transport of a level unit and its central average

`kpTraceCoverChange` is the condition that an automorphism $a$ of a central
extension preserve projection and fix the coefficient subgroup pointwise.
`PreservesPowerCoordinates.transport` gives such an automorphism after
conjugating a power-preserving coordinate change by a covering equivalence
over the identity. A coefficient element lies over the identity, an $n$th
power, which suffices to prove that it stays fixed.

`kpTraceCoverChange.level` pulls a level unit back by $a^{-1}$ and replaces
the level by its image under $a$. For an anti-genuine test $u$ with
coefficient character $\varepsilon$ and a genuine central character $\eta$
with the same coefficient values, `kpTraceCoverChange.average` identifies

$$
  (u\circ a^{-1})_\eta(a x)=u_{\eta\circ a}(x).
$$

Both averages use the same arbitrary measure on the centre. Indeed, for a
central element $z$ write $z=\iota(b)a(z)$ using equality of projections.
Then $a^{-1}(z)=\iota(b)z$ and $\eta(z)=\varepsilon(b)\eta(a(z))$. The two
integrands agree by cancellation of $\varepsilon(b)$ with the inverse
coefficient value from $u$. This gives the transport identity directly from
`centerAverage`.
