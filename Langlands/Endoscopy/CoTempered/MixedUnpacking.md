# Recovering the smaller standard data in the mixed case

`Langlands.Endoscopy.CoTempered.MixedUnpackingStatement` applies the negative-string recovery of Corollary C.5.2 to the calculation of [AGIKMS, §7.6, pp. 132–137](https://arxiv.org/abs/2410.13504v3), case (4c) of Lemma 7.2.3. This is a derived statement in the common packet table.

Write $d=C.d$, $t=C.t$, $m=C.m$, $s=(t-d)/2$ and $x=(d-1)/2$. Use the mixed replacement, prefix, component embedding and initial transposition statements. Assume outside-support vanishing on the tempered rows for this line and commutation of the Jacquet operator at length $t+2$ with the standard induction operator `I.L`.

The component selections for this input form a subsingleton. Given a selection and `MixedUnpacking.Models` for a line label $b$, let $M$ be the smaller multisegment and $(H,\tau)$ its tempered factor. The theorem gives the following conclusions.

* The pair $(H,\tau)$ equals the original tempered factor including its group.
* The original inducing multisegment is $M$ plus $m-2$ copies of $[x,x]_b$ and one $[x,x+s]_b$. This includes $s=0$.
* Every segment of $M$ on the same line starts strictly below $x$.
* Given `MixedStandard.Coordinates` on $M$ using the recovered tempered factor, one obtains `MixedComponentSource.FamilyOrder` on the very same family of inductions `D`.

The models include the smaller standard realization with its own group, GL product models for the transpositions, leading-factor extraction for nontrivial products, the ordered Jacquet projection and `JacquetOccurrence.Unpacking`. The latter supplies prefix operations, singleton extraction models, extension and motion of residual factors, and exclusion away from integral offsets. The models also supply the opposite and positive induction comparison, standard realizations of sorted products and uniqueness across tempered groups. The result does not require a choice of ordinary parameter coordinates to identify the smaller multisegment or tempered factor.
