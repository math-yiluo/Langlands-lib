# Character-orbit root groups under Weil evaluation

`mem_rootGroupPoints_weilEvaluatedTorus_iff` identifies the rational points of
`RelativeRoot.subgroup i a` with those for the evaluated torus and the
base-changed character. This is the root-group identification used in the
apartment comparison for Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*,
Proposition 9.11.1(1).

The proof uses the character-orbit presentation of the Library's root groups.
Pullback preserves the product of a test scheme with the torus or with the
affine line. The line comparison transports coordinate functions by pullback.
Applied to the underlying function of a character, the coordinate formula
agrees with `RelativeRoot.characterValue_baseChange`. Applied to the zero
function it identifies the two zero sections.

Evaluation identifies the conjugation orbit on the product with the torus
because it is natural and multiplicative on test points. Under the product and
line comparisons, Weil adjunction thus carries both the orbit-extension
equation and evaluation at zero to the corresponding equations upstairs. Its
inverse transports extensions in the other direction. Finally the preserved
terminal object recovers the rational-point equivalence.
