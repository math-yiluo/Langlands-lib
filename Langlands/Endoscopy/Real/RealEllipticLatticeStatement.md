# Dual integral root data on the ordinary sign blocks

The two odd spaces in `EllipticInvolution` suggest root systems of type
\(B\), dual to those of type \(C\) used in `EllipticConnected`. This
module gives the coordinate comparison needed for the elliptic torus in
[Kaletha–Mezo, §6.10, Lemmas 6.10.1–2](https://arxiv.org/abs/2605.06922v1)
in the twisted orthogonal case of
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1](https://arxiv.org/abs/2410.13504v3).
The integral formulas are derived from reciprocal weights on ordinary
planes and the trivial weights on the two distinguished lines.

## Integral statement

Both lattices are \(\mathbb Z^m\) with their full dot product pairing.
The lower chamber has two indices for each pair \(i<j\) of equal sign,
and one for each ordinary index \(i\), as in `EllipticConnected.Roots`.
For \(d=1,2\), `lowerVector d` gives respectively
\[
 e_j-e_i,\qquad -e_i-e_j,\qquad -d e_i.
\]
The first summand of `Signed` indexes these vectors and the second
indexes their negatives. `RealEllipticLatticeStatement` states the
existence of a reduced Mathlib `RootDatum` whose roots use \(d=1\), whose
coroots use \(d=2\), and which admits a base with positive roots precisely
in the second summand. This specifies the two blocks separately even when
they have equal size. No index is contributed by an empty block. The
coordinate convention agrees with the difference chain and final axial
vector of `Langlands.TypeBNumberedVectors` within each ordered block.
The existence statement is left as a proposition.

## Calculations

`evaluate` uses only the ordinary coordinates of the complex torus.
`lower_two` evaluates the doubled list, including both kinds of pairs,
by multiplying powers of the coordinate units. Thus for every datum
satisfying `Realizes`, `dual_value` gives exactly the lower root values of
`EllipticConnected.values` by evaluating roots of the flipped datum.
`lower_one` gives an inverse multiplier on an ordinary axis, where the
flipped datum gives its square.

For such a realization the positive short roots are the coordinate basis,
so `span_root` gives the full character lattice. Their coroots are twice
the corresponding basis vectors. Substitution in the reflection formula
shows that each one reverses its coordinate and fixes all others. Induction
on a finite subset constructs any family of sign changes in the Weyl
group, in particular simultaneous inversion. This includes rank zero.

`section_conj` computes conjugation by `ellipticSection` inside the torus
L-group. Its dual torus factor cancels by commutativity. The remaining
action is inversion for odd Weil elements and identity for even ones.
`Realizes.corrected` chooses a Weyl element for each Weil element such that
simultaneously acting on the character and conjugating the torus point
preserves evaluation. The choice works for all exponents of the section.
This is a lattice calculation. Identifying the roots and coroots of the
actual neutral centralizer, realizing Weyl elements in that group, and
checking a pinned L-embedding require further comparisons.
