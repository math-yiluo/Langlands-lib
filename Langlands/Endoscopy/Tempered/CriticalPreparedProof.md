# Proof of the three case reductions

`criticalPrepared` uses the given realization and selects resolutions
from `Ready.bounds`. In the regular multiblock case the block model
gives a lift, and `Ready.weight` applied on the cover gives the
unitary weights when required. For each allowed selection keep the
index and local forms from `Branches`. Apply `Ready.ordinary` to the
given component-form identities, simple twist and regrouping test.
Use `Ready.balance` and `Ready.away` with the singleton exceptional set.
All of these refer to the same predictions.

For the paired case `pairSources` uses `componentForms` with
`parameterImage` and `componentSigns` separately for the two parameters.
This gives both sets of component-form identities. Apply the ordinary
comparison and the lifting implication at each site, use the complement
of the pair for the residual equality and obtain the conditional weights
on the finite cover. Together with the remaining packet and spectral
data this gives `SingletonSources`. For a companion row the auxiliary
plane comes first in this application.

In the exceptional case keep the selection, cover and coefficient data.
Use the block model for lifting and the given component-form identities
for the ordinary comparison. The single-site residual equality again
comes from the test off that site. The expansion and localization
hypotheses transfer unchanged.
