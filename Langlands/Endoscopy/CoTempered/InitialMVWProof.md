# Smooth duality and the two standard module comparisons

`initialMVW` proves `InitialMVWStatement`. It implements the ordered version of the duality argument described in `InitialMVW`. The existence of matching parabolics and the intertwining of their normalized inducing data are hypotheses, collected in `InitialMVW.Inputs`.

## Duality of the two inductions

Let `Transport` relate an induction $L$ to an induction $R$. The parabolic of $L$ has compact quotient, and ambient unimodularity gives the measure used in `Induction.exists_integralDualEquiv_of_section`. The square condition on the normalizing character permits the same normalization on both sides. Thus the smooth contragredient of the induction identifies with induction of the smooth contragredient (`normalized`). Smoothness of the inducing representation follows from smoothness of the finite tensor product of the segments and of the residual factor. Pull this equivalence back by the given automorphism $\theta$ and apply `Induction.transportSmoothInducedEquiv` to the supplied equivalence of parabolic representations. This identifies the pullback along $\theta$ of the smooth dual of the induction along $L$ with the induction along $R$ (`duality`).

The midpoints of matching inductions are negatives of each other position by position. So nonincreasing midpoints on the positive side correspond to nondecreasing midpoints on the opposite side, and conversely (`order`).

## The fields of `Comparison`

* `twice` is the hypothesis on $f$.
* `trivial`: `Inputs.empty` identifies each good tempered entry with an induction with empty multisegment, which has no segments to order. The identity is a head map of the irreducible entry: every surjection from it to an irreducible representation is nonzero, hence injective, so its kernel is zero like that of the identity (`self`). The isomorphism transports this head to the induction (`HasHead.of_equiv`). The empty multisegment is positive, and `Inputs.tempered` gives temperedness.
* `index` and `unique` are projections of `Inputs.unique`.
* `sub`: take standard data of $q$, that is a positive induction $L$ with nonincreasing midpoints and head $q$. `Inputs.forward` gives a matching opposite induction $R$, which has nondecreasing midpoints, and `Transport` from $L$ to $R$. Dualizing the head map gives an injection of the smooth dual of $q$. The isomorphism of `Transport.fixed` on the class of $q$ and the equivalence `duality` turn it into an injection of $q$ into the induction along $R$ (`inject`).
* `ag`: take a positive multisegment and an embedding of $q$ into an opposite induction $R$ with nondecreasing midpoints and good tempered tail. `Inputs.backward` gives a matching positive induction $L$, with nonincreasing midpoints, and `Transport` from $R$ to $L$. Compact open subgroups are cofinal at the identity, so the smooth dual of the embedding is surjective. The same identifications give a surjection from the induction along $L$ onto $q$. `Inputs.head` supplies some irreducible head of this induction. Its kernel equals that of every surjection onto an irreducible representation, in particular that of the new surjection onto $q$. Hence the new surjection also satisfies `HasHead` (`quotient`), and `Inputs.tempered` gives temperedness.

## `HeadAt`

Take any induction $L$ with nonincreasing midpoints and head $q$. As for `sub`, `Inputs.forward` and `inject` give an embedding of $q$ into the matching opposite induction $R$. Reflecting each opposite segment of $R$ recovers the recorded label of the corresponding segment of $L$ by double duality, with the same length. Reindexing the finite list by the equality of the numbers of factors therefore gives the exact list required by `HeadAt` (`labels`).
