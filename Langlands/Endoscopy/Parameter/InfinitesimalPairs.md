# The pair count of a family of Arthur parameters

AGIKMS, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, §4.1, pp. 80–81, defines $r(\psi)$ after decomposing the infinitesimal Weil parameter into irreducibles. Here the input is a finite family of GL Arthur classes over the Weil subgroup of a quadratic extension of $p$-adic fields. `infinitesimalClasses` takes the Jordan–Hölder multiset of the restriction with both $\mathrm{SL}_2$ variables equal to the Artin norm diagonal. Invariance under simultaneous conjugacy makes this a function of the class.

Writing $M$ for the multiset sum over all the input classes, `infinitesimalPairs` computes `DualPairs.pairCount` on $M$ with the conjugate-dual involution. Combining all multiplicities before counting allows pairing across distinct summands. `infinitesimalPairs_apply` identifies the same calculation on representatives with `weilPairCount` on the family of infinitesimal homomorphisms, in the form needed by `betaProduct`.

Given a labeling of $M$ by pairs and distinct unpaired fixed points, `infinitesimalPairs_labeling` proves that the result equals the number of pairs. `infinitesimalPairs_exists` constructs such a labeling under invariance of $M$ by conjugate duality, using the multiset induction in `DualPairs`. These statements use the Jordan–Hölder multiplicities. Splitting the underlying representation and establishing invariance from a parameter pairing are separate questions.

The count is independent of the quadratic lift and the ordering by lift independence of the involution and reindexing the multiset sum. It is unchanged by swapping the two $\mathrm{SL}_2$ factors or replacing one summand by its Deligne diagonal because the infinitesimal homomorphisms agree.
