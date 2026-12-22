# Recovering the standard blocks from their character

The factor comparison in AGIKMS §7.3, pp. 126–127, uses a multiset of twisted Weil blocks. The lemma `InitialOrdinary.shapeOfTrace` recovers `InitialFamilyShape` from the character identity for such a multiset. It assumes positive block lengths, triviality of the Weil representatives on the Deligne factor and `DirectSumLStatement`.

For a label, doubled midpoint and length, `term` is the product of the Weil trace, the half-norm raised to the doubled midpoint and the trace of the corresponding representation of $\mathrm{SL}_2$. Twisting the Weil representative and restricting the associated block to the diagonal gives a model with these entries up to a change of indices. Taking traces gives `modelCharacter`.

Realize the multiset of models as a direct sum. Its character agrees with the given character at every group element. Evaluation at the identity equates the dimensions. Complete reducibility and the character criterion then give an intertwining equivalence. As in the character argument for the Arthur shape, this equivalence supplies a simultaneous conjugation of the matrices. Transporting the direct sum presentation and using positivity to recover the original lengths gives the required shape, with multiplicities retained.
