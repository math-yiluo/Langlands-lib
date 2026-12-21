# Equivariance of the comparison on the full group

In the proof of Lemma 6.3.2 of AGIKMS, *Local intertwining relations and
co-tempered A-packets*, §6.3, the dual operator preserves the full-group
summands even when the comparison of operators uses the two support
spaces separately. This module states a criterion for transporting the
full-group endomorphisms used in `SummandPair`.

Write $j:H\to G$ for the restriction map of an `AubertModel`, $D$ for
its duality functor on the subcategory $Q$, and $\iota:D(\sigma|_H)\simeq
\rho|_H$ for its comparison isomorphism. Suppose $a\in G$ acts on the
image of $j$ by a continuous automorphism $\theta$ of $H$ in the sense
that $aj(y)=j(\theta y)a$. If $Q$ is stable under pullback by $\theta$,
`twist` gives the resulting functor $E$ on $Q$. For a representation
$\pi$ of $G$, `componentMap` is $c_\pi=\pi(a)$ from its restriction to
the pullback.

`EquivariantAt` requires such data and a natural isomorphism
$\alpha:D E\simeq E D$ satisfying

$$
E(\iota)\circ\alpha_{\sigma|_H}\circ D(c_\sigma)
= c_\rho\circ\iota.
$$

This is a condition on the chosen comparison and the action of the
representative. It includes any sign in the choice of $\alpha$.

`AubertEquivarianceStatement` assumes that $Q$ is stable under retracts.
When $j$ is surjective, or its image has index two and `EquivariantAt`
holds for one element outside that image, conjugating the dual of every
restricted full-group endomorphism by $\iota$ again gives a restricted
full-group endomorphism. These are the two conditions of
`FullEndomorphisms`. The statement does not construct the natural
isomorphism for disconnected groups.
