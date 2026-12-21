# Arthur actions on a standard module and its tempered kernel

The compatibility in AGIKMS §1.9.1 and the sequence of Proposition 4.5.2
requires the **same** action on the middle representation to induce the
prescribed action on the quotient and restrict to the prescribed action on
the tempered submodule. Here both prescribed actions have `ArthurNormalized`
presentations for the same pinned twist and additive character. The middle
representation is the `model` of the quotient presentation.

`fixes_model` applies `TwistedGL.temperedInductionWhittaker` to the actual
blocks and exponents. The functional fixed by the action is a nonzero
multiple of the spanning functional, so the action fixes the entire line.
`fixes` pulls a functional on the quotient back along the surjective
Langlands projection. `descends` uses proportionality to this projection to
obtain the descent formula for every intertwiner to the given quotient.

For `restricts` the kernel is assumed irreducible and tempered and its action
intertwines the pinned twist. A nonzero Whittaker functional on it exists by
`analyticTemperedWhittakerType`. The upper unipotent group is a limit of
compact subgroups and the character is locally constant, so exactness of
Whittaker functionals extends this functional across the inclusion. The
extension is fixed by the middle action and its restriction is fixed by the
kernel action. Descent makes the kernel stable. Applying the injective
Whittaker coefficient map of the kernel and using equivariance now identifies
the restriction pointwise. This proof does not require a genericity hypothesis
on the quotient.
