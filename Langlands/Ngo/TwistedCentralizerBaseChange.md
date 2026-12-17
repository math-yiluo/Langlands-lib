# Base change for the comparison on an outer form

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.1, pp. 29–30,
constructs the centralizers by a stabilizer and its pullback along the
Kostant section. `TwistedCentralizerBaseChangeStatement` formulates the
resulting functoriality of the comparison in the setting of étale twists.
The reason to expect functoriality even for a nonflat change of base is
that the comparison has a formula on every framed test scheme.

Fix split data over a field in good characteristic, a characteristic map
and a Kostant section. Take a toral twist, a pinned group twist, and a
`KostantPair` over a scheme $S$ over the field. For an arbitrary morphism
$j:S'\to S$, take such twists and a pair over $S'$ for the same split data
and the pulled back torsor. There is a unique `BaseChangeCharts` satisfying
`Compatible`. The three scheme isomorphisms from the pullbacks of the group,
the Lie scheme and the characteristic base to their new models must carry
each framed point to the point with the same split coordinates.
`overPoints` evaluates a pullback isomorphism on an $S'$-test via the
adjunction for $j$.

On every test these bijections respect multiplication, the adjoint action,
the characteristic map and the section. The two Lie points give the same
inverse images of the regular and regular semisimple opens. For any two
comparisons given by the same split comparison in frames, evaluation on a
group element fixing the section at the invariant of a Lie point commutes
with these bijections. This describes both source and target stabilizers
inside the ambient group, also for tests admitting no global frame.
