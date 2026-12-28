# Prescribing the archimedean signs of ordinary determinants

Arthur, *The Endoscopic Classification of Representations*, §7.2,
pp. 398–399, fixes the local quadratic determinants before choosing
the primary parameters. At real places the even-dimensional case has
specified signs, and the odd-dimensional case permits a choice. At
finite places the prescriptions include the distinguished place and
the auxiliary data of (7.2.6).

`LateSignsStatement` gives the simultaneous character construction over
a totally real number field $K$. For each index in a finite family
take a continuous character of square one on the units of the whole
infinite adèle ring and such a character on each multiplicative group
$K_v^\times$ for $v$ in a finite set $S$ of finite places. There is
no global character among the inputs.

The resulting Hecke characters have square one and agree with every
prescription, including the complete restriction at infinity. An index
with entirely trivial prescriptions gets the trivial Hecke character.
At any finite place outside $S$ at most one index ramifies, and every
character kills the principal units. At dyadic places and on an extra
finite avoidance set $R$, still outside $S$, every local character is
trivial. This strengthens Arthur's unramified requirement there.

The additional arithmetic step beyond `LateQuadraticStatement` is to
extend the infinite characters. An infinite idèle whose class is a
square is itself a square in the infinite factor. Indeed, the principal
correction is a square at every finite place and hence globally by
`Arithmetic.LocalPowerDescent.exists_pow_eq_of_eventually_prime`.
Separation in the profinite square quotient of the idèle classes then
allows extension of each infinite character with exponent dividing two.
These extensions supply the initial Hecke characters for the simultaneous
finite prescription. Choosing parameters with those determinants and
globalizing the cuspidal blocks are separate problems.
