# The division determinant window

Let `D` be a finite-dimensional division algebra over a nonarchimedean local
field `F`, with its `F`-module topology. The order of the determinant of left
multiplication is an integer-valued homomorphism on `Dˣ`. A scalar of valuation
one shifts this order by `dim_F D`. The clopen set `divisionDeterminantWindow`
consists of the units with determinant orders from zero inclusive to that
dimension exclusive.

When `D` is central, the window is compact. The compact left quotient by the
center has a compact set of representatives in `Dˣ`. On that set the determinant
order takes finitely many values. Every element in the window is a scalar times
a representative, and the order condition bounds the valuation of the scalar.
A bounded interval of valuations gives a finite union of translates of the
compact valuation-ring units. The window is a closed subset of the resulting
compact set of scalar multiples.

The pushforward `divisionWindowMeasure` takes the restriction of a Haar measure
to the window and maps it to the central quotient with its Borel σ-algebra.
The powers of a central scalar of order `dim_F D` give fundamental windows of
any starting degree. A translated window has the same measure on sets pulled
back from the central quotient, so the pushforward is left invariant. The
window is open and contains the identity. For a central algebra it is compact,
so the pushforward is finite and positive on the compact quotient and is Haar.

## Source

Badulescu, *Correspondance de Jacquet–Langlands pour les corps locaux de
caractéristique non nulle* (2002), §6, printed pp. 745–746, normalizes the
central quotient and the elliptic torus measures in the pairing. The determinant
window implements the central quotient Haar measure using the same fundamental
window construction as `Langlands.BaseChange.windowMeasure` for the split group.
