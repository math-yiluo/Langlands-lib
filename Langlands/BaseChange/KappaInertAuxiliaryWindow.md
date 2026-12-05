# Open cuspidal test sets at inert places

At a finite place whose extended ideal is prime, there is a unique upper place
and `uniquePlaceTensorEquiv` identifies the completed tensor with that upper
completion. The local comparison of the norm-kernel Hecke character gives the
norm kernel on units of the completion. Its unramifiedness gives triviality on
the units of the valuation ring, using the comparison of the local value group
with the adic valuation.

`exists_kappaInertAuxiliaryWindow` applies
`KappaUnramifiedCuspidalTestStatement` to get an open set of regular elliptic
elements where a cuspidal test has nonzero `κ`-orbital integrals. By
`KappaTrivialCentralizerRestrictionStatement`, one point in that set is conjugate
to a restriction of scalars. Pull back the set along restriction followed by
this fixed conjugation. The pullback is open by continuity of restriction and
contains the upper point. Its restrictions are regular elliptic by conjugation
invariance, and the conjugate restrictions retain the orbital nonvanishing.
