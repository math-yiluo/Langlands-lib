# Conjugation of a regular character on a full zero group

Suppose \(^{0}G=G\) and the split Lie component is trivial. The slice tests are
then all smooth compactly supported functions on \(G\). Transport the regular
character and its Haar measure along `fullSliceEquiv`. The resulting character
is locally integrable by `locallyIntegrable_fullSliceCharacter`.

Haar measure on the realized reductive group is left and right invariant.
Pulling a test back along conjugation by \(a^{-1}\) conjugates its integrated
operator by \(\pi(a)\), as the vectorwise integral shows. Trace cyclicity
therefore gives identical pairings with smooth compactly supported tests for
the character and its conjugate by \(a\).

Uniqueness for locally integrable functions gives equality almost everywhere.
If conjugation by \(a\) preserves the regular set, the two functions are
continuous there. The regular set is open and Haar measure has full support,
so `fullSliceCharacter_conj` gives equality at every regular element.
