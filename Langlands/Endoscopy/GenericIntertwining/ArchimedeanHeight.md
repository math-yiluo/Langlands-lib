# Rational-character heights and complex parameters

`archHeight` implements $H_M$ of AGIKMS §1.3 on the rational points of a
group scheme over $K=\mathbb R$ or $\mathbb C$. It is a homomorphism
into the additive group $\operatorname{Hom}(\operatorname{Rat}(M),\mathbb R)$,
written multiplicatively in Lean. Evaluation at a character is the
logarithm of the normalized absolute value of its value on the point.
`exp_archHeight` recovers the absolute value. Multiplicativity of
character evaluation in both arguments and positivity of the absolute
value on units prove the homomorphism laws.

`archPairing` extends evaluation to complex parameters. Following the
tensor convention in `Langlands.Endoscopy.LocalHeight`, it places the
scalar factor first. On $s\otimes\chi$ the pairing is $s H_M(z)(\chi)$.

For affine $M$, let $f$ be a continuous homomorphism from the full Levi
of a smooth parabolic pair $P$ to the rational points of $M$ with their
canonical topology. This map specifies how the smooth points are read
in algebraic coordinates. By continuity of rational character evaluation,
`ArchimedeanSplitLog` applies to each character composed with $f$.
`archHeight_eq` identifies its evaluation on $H_M(f(z))$ with the
corresponding real weight on `P.splitCoord z`.

The weights are additive in the character, as can be checked by evaluating
on split exponentials. Complex scalar extension gives `archParameter`
with values in `P.ComplexDual`. The identity `archParameter_splitCoord`
identifies its evaluation on `P.splitCoord z` with the full tensor pairing
at $f(z)$ by induction on tensors. Finally `WeylLift.archParameter_pull`
proves that composing $f$ with the full Levi equivalence pulls the smooth
spectral parameter back along the induced split equivalence.
