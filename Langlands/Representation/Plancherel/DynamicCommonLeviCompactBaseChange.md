# Base change of full-domain compact continuations

The local parameter calculation in Waldspurger, *La formule de Plancherel
pour les groupes p-adiques*, VI.4.1(ii), printed pp. 311–313, uses a single
fixed inducing representation for each family of operators. An equivalent
representative of a twist gives the same operator after translating the
parameter and transporting the compact vectors.

`pairFullDomainRegion_baseChange_iff` applies full-domain naturality of the
standard integral. `compactFamily_baseChange` restricts the induced
intertwining square to the fixed compact spaces. For
`compactContinuation_baseChange`, the Laurent numerator and denominator
are first translated in the parameter and the numerator is conjugated by
the fixed compact vector equivalences. The full-domain square then proves
that these data continue the actual operator for the new representative.
The new regular region is the translated preimage of the original one.
