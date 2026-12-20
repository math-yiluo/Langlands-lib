# Reduced twists and supercuspidality

This module derives the two equivalences of Corollary C.4.5 of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, p. 176, under explicit inputs
from the tempered theory. A label $p$ represents an irreducible tempered
representation, $[p]$ its unit vector and $F(x)$ the first derivative at
$\rho|\cdot|^x$ on the positive cone of the Grothendieck group. Write
$m(d)$ for the multiplicity of $\rho\boxtimes S_d$ and $e(d)$ for the
pairing at the corresponding generator when it occurs with good parity.

`blockExponent d` is $(d-1)/2$. At this exponent, `BlockSignCondition`
requires $e(2)=-1$ for $d=2$, and an occurring predecessor of length $d-2$
with opposite sign for $d>2$. In the multiplicity-one setting,
`TopPacketDerivative.first_zero_iff` derives the vanishing test from the
packet identity and rank compatibility, given the correspondence between
the relevant good occurrences and these labels and pairings. A generator
has order dividing two, so distinct character values are opposite.

`TwistDerivatives` assumes vanishing for negative twists by temperedness,
support at the positive endpoints of present blocks, the preceding simple
block test, and the `PreviousDerivative` inputs when a repeated block has
vanishing full derivative. `repeated_nonzero` uses the last input to rule
out vanishing of the first derivative, since that would force every positive
power to vanish, including the one just below full multiplicity.
Thus `TwistDerivatives.reduced_iff` characterizes vanishing for all $x\ne0$
by `ReducedBlocks`, which bounds each multiplicity at $d\ge2$ by one and
imposes the sign conditions at each present block of those lengths.

`supercuspidal_iff_reducedBlocks` uses this criterion on every unitary
cuspidal line. It assumes supercuspidality implies discreteness and
vanishing of every first derivative, and failure of supercuspidality is
detected by some such derivative. The remaining inputs are that a nonzero
untwisted derivative forces the parameter multiset to contain both
$(\rho,1)$ and $( {}^c\rho^\vee,1)$ with multiplicity, and that discrete
parameters are multiplicity free with self-dual length-one classes for
this duality. `no_unitary_pair` excludes that pair by counting. This proves
that supercuspidality is equivalent to discreteness and `ReducedBlocks`
on every line. The detection, induction and discreteness inputs are separate
representation-theoretic assertions.
