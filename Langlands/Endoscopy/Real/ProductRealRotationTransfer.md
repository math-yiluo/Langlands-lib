# A character comparison using the ordinary invariant of a rotation

Fix the signs $z$ of a real quadratic space, a rotation tuple $l$, a target $\delta$ and a cocycle $b$ arising from a special orthogonal conjugator as in `IsRotationInvariant`. For weight signs $u$ and assigned signs $v$, `IsRotationInvariant.assignmentFactor` multiplies the following quantities.

* The ordinary pairing of the class of $b$ with $v$.
* The ratio `signLabel m z v / signLabel m z u` and the shuffle sign for $u$ in chamber coordinates.
* The mixed root factor for $v$ at the determinant `mixedDisc` of one minus the action on the rectangular block between its two eigenspaces.

Assume `StrongRotation` on the coordinates of $l$. `assignmentFactor_eq` identifies this product with `blockScalar` for **any** marking of the target. The pairing supplies the change of marking by `IsRotationInvariant.pairing_eq`. The other substitutions are `blockScalar_marking`, `blockScalar_mixed` and the circle identity `mixedDisc_circle`. A marking exists by geometric conjugacy. Consequently the factor is independent of the choice of conjugator at the fixed target. Its norm is the reciprocal of the norm of the mixed trace product, since the labels and shuffle have square one.

For $v$ of the same signature as $u$, `assignedTrace` permutes $l$ to match the two sign patterns and evaluates `SignBlock.pairedTrace` at the parity of the given move. It adds the two products of block traces whose parities have this product. Assume `IsClassTrace` on both blocks for the restrictions of the chamber weight, including the prescribed empty block convention. With nonzero ambient denominator, `assignedTrace_eq` allows any matching permutation. The two evaluations agree by passing to `Chamber.blockValue` and using its permutation independence.

`Frame.weightedCharacter_transfer` evaluates the spectral character sum weighted by the rotation label of $u$ at a Cartan lift of $\delta$. The result is the ambient compact Cartan numerator sign times the sum over $v$ of `assignmentFactor` times `assignedTrace`. The proof substitutes the preceding identities into `Frame.weightedCharacter_subgroups` using a marking and a family of matching permutations.

This comparison assumes the even degree equation, `IsConnectedRealPoints`, a compact Cartan with preconnected subgroup, a positive system, independent frame forms, Haar measure on the norm-one subgroup `R.zeroGroup`, matching orthogonal and discrete data, an oriented exponent, a rotation model and complex chart, the two class trace hypotheses, strong rotation, the conjugator invariant and a lift. It neither constructs the matching packet data nor identifies the coefficient with a Whittaker-normalized transfer factor.
