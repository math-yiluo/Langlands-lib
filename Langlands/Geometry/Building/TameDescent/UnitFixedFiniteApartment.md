# A chart through a point fixed by extended split torus units

Kaletha and Prasad compare tori in the special fibre of the full
segment model in *Bruhat–Tits Theory: A New Approach* (2023),
Proposition 9.3.11(1) (printed p. 337, PDF p. 368). The proof here adapts
the argument to a singleton, using its full model for the split torus
closure and its neutral model for integral conjugacy. The authors'
*Corrections and additions* of 1 November 2024 (PDF p. 39) give
the corrected references for the source's conjugation and apartment steps.

Choose any translated apartment through the point and index the model
family by that singleton. Axiom 4.1.20(3) supplies a split reference torus
whose special fibre is maximal split in the neutral special fibre.
UR 4 identifies the base change of the full singleton model with the
upper full model, whose integral points are the intersection of the
character-valuation kernel with the stabilizer of the point's upper image.

The hypothesis of fixation by the extended torus units lets
`unitFixedNeutralTorusData` recover the split torus closure in the full
model and factor it through the neutral component. Integral conjugacy
places this source inside a conjugate of the reference split torus.
By the neutral point-group clause of Axiom 4.1.20, the conjugator fixes
the chosen point. Multiplying the original chart translate by this
conjugator gives the required chart and torus factorization.
