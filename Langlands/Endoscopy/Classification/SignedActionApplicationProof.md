# Constructing the action and extracting finite order

`signedActionApplication` proves the [application statement](SignedActionApplication.md).

`GeneralLinear.exists_twists` applies `TwistedGL.standardDescent` separately
at each occurring label. Choose the resulting operator on the chosen GL
model and use the identity on unused labels. The first two descent
properties give the required involution and intertwining law.

Each residual support element has an occurrence. Fibre constancy lets
`leviSignedTrace` identify the extension for any choice of this occurrence.
Use its multiplication law in [`Operators.action`](MultiplicativeActionProof.md),
with the normalized unit, naturality and translated composition. The
composition formula first expresses the unpaired operator at $ww'$ using
the translate by $w'$. Naturality then moves the inner extension through
the translated operator. The evaluation on words is
`selfMap_eq_pairedOp`. The same hypotheses give `normalized_bijective` and
`selfMap_bijective`. `ChangeCancels` applied to a value of the normalized
output proves `RebasedValues`.

For `ResidualValues`, `SignedLifts` makes the identity Weyl action trivial
on Levi points. `ScalarAt.one_apply` uses the identity signed tensor
to give the extension scalar at $b$ before the representative change.
`NormalizedUnit` gives the unpaired identity on values, and extensionality
of sections gives the scalar action of the residual generator.

Finally [`finiteActionOrder`](ActsOfALIRProof.md) applies to the single
map `p.word` and this family of actions. For $n$ the order of
$p.\mathrm{word}(z)$ in the finite group, $n>0$ and
$$
 (R.\mathrm{selfMap}\ p\ z\ c)^n =
 A_c(p.\mathrm{word}(z)^n) = A_c(1) = 1 .
$$
This identity holds on all normalized induced sections. It furnishes the
finite-order input used in the scalar argument of AGIKMS §1.10, p. 32,
before any restriction to irreducible constituents. The proof assumes the
product trace identity, residual ECR2, fibre constancy and the unpaired
identities at the chosen parameter.
