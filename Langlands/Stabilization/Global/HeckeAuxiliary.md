# Change of auxiliary data and the stable summand

Arthur, *The Endoscopic Classification of Representations*, §3.2, p. 134,
distinguishes the dependence of transfer on an auxiliary embedding from
the independence of the evaluated summand. `HeckeAuxiliaryStatement`
states this comparison for connected presentations with compatible
changes to a common auxiliary group. It uses the character twist step of
`HeckeTwistStatement`, motivated by *The invariant trace formula II.
Global theory*, Lemma 4.3, p. 518.

## Orbital comparison

`HeckeRows` is the orbital input from endoscopy on the Hecke spaces.
At each regular row of the new group it gives a row of the old group
and a nonzero multiplier. Both the transferred orbital integral and the
stable orbital integral of the weighted pullback acquire this multiplier.
This is the form of the row transformation in
`Endoscopy.Global.TransferData.AuxiliaryComparison` after passing to
the Hecke evaluations. The identification with these evaluations is an
input. Matching persists. A nonzero row with multiplier different from
one changes its value, which detects dependence of transfer whenever such
a row occurs.

## Recursion

`HeckeDiagram.Change` records the data down the proper endoscopic
descendants. At each pair of sites it requires the operator comparison
for the ordinary trace, a bijection of proper classes preserving
`Setting.iota`, and the row transformations for the corresponding
lower pullbacks. The conclusion `Transport` compares the invariant
forms, the proper sums and the residual forms. The two active sets of
classes at a finite level need not agree.

`Refinement` places two such changes over a single quasisplit group,
with a common transfer from the original source. Existence of the
refinement with the indicated orbital and trace formula data is a
hypothesis. At any nonnegative radius, any two transfers of one test
give the same recursive stable value. Since the elliptic coefficient
is attached to the original class, this also identifies the weighted
summand. The source Hecke stage in this last assertion can be twisted.
