# Iterating induction for the shortened segment

`MixedShortInductionStatement` is an internal lemma for the shortened segment used in [AGIKMS, §7.6, step (c), p. 132, and Theorem C.4.4(2), pp. 175–176](https://arxiv.org/abs/2410.13504v3). It addresses the passage from column calculations to the representation on the right of a residual embedding.

Fix a packet table with Jacquet data in a tower. Assume the nonnegative integral column operator $I$ reflects zero. Given the four series of `PairSeries` at a block of length $d$, there is a `Run` of any length $l$ starting at any group $H$, with linear rank $n=\operatorname{rank}(b)(d-2)$ using truncated subtraction. Each step uses normalized induction of an exterior tensor product along a listed Levi. Its linear factor must realize the columns of $I$ on **every** irreducible of the current group. A run can also be empty, or use the identity for any number of repetitions at rank zero when $I$ is the identity. In particular the interior of a block of length two needs no choice of rank-zero parabolic.

For every run, including those supplied independently with these column properties, `Laws` gives the following conclusions.

* The final group $G$ is in the same family as $H$, with degree increased by $2nl$.
* An injective intertwiner between smooth representations of $H$ gives an injective intertwiner between the two iterated inductions.
* If $I^l$ on the basis vector of $q$ is the single basis vector of $z$ with coefficient one, the model of $z$ is equivalent to the iterated induction of the model of $q$.

These conclusions supply the transport and realization properties used in `MixedTailModels.Induction`. The statement leaves comparison with the negative model and changes of induction order to separate arguments.
