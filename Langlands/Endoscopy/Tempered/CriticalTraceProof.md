# Proof of simultaneous specialization

`criticalTrace` first applies `criticalMW` to the assembled row and
adelic formula. Retain its comparison and expansion, together with
`AtParameters`. After the choice of simple sites and spectra, specialize
`criticalSites` to that expansion. Restrict its bounds and coverage to
the radius and class of the assembled parameter.

Unpack `atTwist` and apply the twisted comparison at these sites with
exactly its barred group, common values, predictions and regroupings.
This gives `Balanced`. The lifting conclusion follows by using the
infinite and finite models in `Block`. The coefficient formula applied
to the data of `Half` gives the half-weight.

Apply `criticalProper` with the same expansion, spectra and predictions.
The reverse implication of its proper sum criterion gives the residual
equality at each site outside the designated finite set. For a selected
site the simple twist coefficient formula identifies the diagram weight.
Use that identification and the component-form identities in the second
part of `criticalProper`. The two regroupings and descent supplied by
`atExpansion.regroup` then give the classical comparison.
