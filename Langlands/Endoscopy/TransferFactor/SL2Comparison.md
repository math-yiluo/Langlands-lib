# Uniqueness of the comparison class for elliptic SL₂

`SL2.IsComparison C c` specializes the comparison equation of Langlands and
Shelstad, *On the definition of transfer factors*, §3.5, to the matrix model
of `SL2.Choice`. The arguments below deduce uniqueness from the change of
choices in §§2.5–2.6. The embedding on the endoscopic side has matrix part
`SL2.sectionH C`, as shown by `SL2.comparison_iff`.

For a reduced pairing with finitely many roots and at most one simple root,
`IsDualSplitting.rigid_of_subsingleton` proves rigidity of the Tits
representatives. When every simple lift exists, uniqueness and the braid
condition follow from `DualTits.simpleLifts_of_subsingleton`, and rigidity
follows from `isDualTitsRigid_of_simpleLifts`. Otherwise even one letter in
a word with a lift would supply all simple lifts. Only the empty word can
occur, and both matrices are the identity.

Under `SL2.IsChoice C χ s`, the two roots are $2$ and $-2$, so the pairing
is reduced. `SL2.comparison_class` applies `chiEmbeddingConjugacy` and
`ChiChoiceChange.chiChoiceChange` to the two ambient embeddings. Conjugation
by the endoscopic section acts on the dual torus by the specified action.
The comparison equation and injectivity of the torus embedding therefore give

$$c(w)=a(w)\,w(t)t^{-1}$$

for one dual torus element $t$ and all $w$. By `SL2.cocycleLaw` the two
functions are cocycles. The pairing is multiplicative on cocycles and kills
the coboundary. Hence `SL2.hasValue_iff_pair` identifies the value at each
point with the evaluation of the character for **any** one comparison.
`SL2.hasValue_unique` also uses existence at the identity from `IsChoice`.

In characteristic zero, given `LocalClasses d`, `IsChi d χ` and base change,
`SL2.pair_eq_inverseRestriction` uses the value supplied by `sl2Transfer`
at each point to identify the whole character with the inverse restriction
of χ. This last conclusion uses the base change hypothesis for the given
pairing.
