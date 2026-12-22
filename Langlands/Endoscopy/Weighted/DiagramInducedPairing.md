# Evaluation of the induced pairing on the diagram lifts

For the root fields in `DiagramTransferRoots.support`, take the product
of their induced tori and the corresponding complex dual tori. The
construction `inducedPairing` multiplies the ordinary pairings. Projecting
a cycle gives a cycle on every factor, so the four pairing laws follow
by multiplication of the laws on individual factors.

A `WeilLift` specifies signed representatives as in Mœglin–Waldspurger
I.2.2, p. 30, reciprocity with the quadratic compatibilities of
`RootParameterSign`, and continuous characters agreeing with the diagram
on units of the fields. Their restriction to the fixed field must have
the norm subgroup as kernel. `NormCharacters.weilLift` takes the characters
and the kernel identity from the very extensions used to define the
root product. `WeilLift.parameter` assembles the induced cocycles. It is
a cycle for continuous Weil map, and `parameter_sign` evaluates the
product on opposite embeddings by the inversion sign.

For the semisimple point $\epsilon$, the product pairing on
`diagonalLift` and `parameter` is

$$
\prod_{i\in\mathrm{support}}\chi_i(\mathrm{lift}_i(\epsilon))
= \mathrm{leading}(\epsilon)\,\mathrm{typeThreeCorrection}.
$$

The first evaluation follows by restriction to each root stabilizer and
reciprocity. The second is `leading_lift` under the assumption that the
asymmetric characters are trivial. This compares the explicit root
arguments of I.2.2, p. 33, with the induced pairing. The pairing on the
remaining enlarged complex is a separate factor.
