# Counting separating walls

`Transport.lengthRules` derives `Transport.LengthRulesStatement` from the
root-level description of separation in `FacetWallSeparation` and the action
on segments in `FacetHeckeWalls`.

For three regular positions \(p,q,z\), the walls separating \(p,z\) form
the symmetric difference of the sets for \(p,q\) and \(q,z\). Indeed, the
three root coordinates all lie strictly on one side or the other of a given
root level. A change of side between the first and last positions occurs
exactly when one of the two intermediate comparisons changes side.
For finite sets the cardinalities therefore add exactly in the disjoint case.

Applying a motion to both endpoints sends the separating set bijectively to
the new one. The inverse motion proves surjectivity and gives invariance of
length under inversion. Apply the counting rule to \(m^{-1}c,c,nc\).
The second set is empty when \(n\) has length zero. When \(n\) is a simple
reflection it is a singleton, so its wall is either added or removed.

For additive lengths apply the disjointness criterion to \(c,mc,mnc\).
The product over the union splits into two finite products. Reindexing the
second by the action of \(m\) and using invariance of each wall parameter
identifies it with \(q_n\).
