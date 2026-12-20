# Weyl classes and transport of Borel pairs

AGIKMS §1.7, pp. 23–24, first takes the transporter of two connected Levis
modulo the connected source Levi, then chooses the class modulo the torus
carrying the Borel pairs onto each other. `Frame.WeylRange` in
`Langlands.Endoscopy.ClassicalTits` specifies both identifications on rational
points in the split matrix coordinates of `TitsProduct`.

Let $D,E$ be the two parabolic data and write $M_D^\circ$ for the intersection
of `D.M` with `A.connected`, and similarly for $E$. `A.Based D E g` requires
that conjugation by $g$ carry $M_D^\circ$ onto $M_E^\circ$ and match their
upper triangular and diagonal subgroups. `Frame.Upper` and `Frame.Diagonal`
use the defining matrices in the splitting basis. In particular the triangular
test is imposed only on elements of the connected Levi.

`A.WeylRange L M D E` requires three properties.

1. `Frame.Classifies` of `TitsSplitBC` characterizes the connected Levi
   transporter by factorizations $g=N(a)m$ in coordinates, with $m$ in
   $M_D^\circ$ and a unique allowed based relative action $a$.
2. Each allowed based relative $a$ has a rational representative with the
   specified matrix $N(a)$ which carries the Borel pairs.
3. For the transporter of Borel pairs the analogous factorization criterion
   holds with $m$ diagonal in $M_D^\circ$, again with unique $a$.

The same $a$ indexes both factorizations for a transporter of pairs, by the
uniqueness in the first property. In a faithful frame this identifies the
class of $N(a)$ modulo the diagonal subgroup with the $w_T$ of §1.7.

`BC.ClassificationStatement` asserts `Frame.WeylRange` for every pair of
standard flags in the split symplectic and odd special orthogonal groups over
a p-adic field, with the actual parabolics and levels of `TitsSplitBC`.
