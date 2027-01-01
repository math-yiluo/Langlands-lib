# Field independence of the translated joint law

`translatedLaw` proves `TranslatedLawStatement` by applying
`translatedLaw_of_heightLaw` from `FacetTranslatedLawReduction` to
`heightLaw` from `FacetHeightLawProof`.

Over each field the reduction changes variables from \(x\in K\) to
\(g=nxn^{-1}\in nKn^{-1}\). Conjugation preserves Haar measure here because
\(n\) belongs to the integral subgroup of mass one. The translated height
becomes \(H_Q(nx)=H_Q(gn)=H_Q(g)\) by right invariance under that subgroup.
On the enclosing grade the event \(\rho(x)=\sigma\) becomes the event that
the action of \(g\) is \(\tau_{0,d}\sigma\tau_{0,d}^{-1}\).

The restrictions of the common grade isomorphisms give the same transported
residual for the smaller compact over both fields. The enclosing compacts
also have a common transported residual. Thus the `outerMass` clause of
`heightLaw` applies at the target position \(v'\) with the same height and
the same conjugated permutation on both sides. It equates the normalized
masses, giving the desired equality at \(v\).
