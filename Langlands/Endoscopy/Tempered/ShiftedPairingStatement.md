# The residual shift of a paired extension

In AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, §1.10 pp. 30–32 and Appendix D.2 pp. 181–182,
the trace identity on the Levi and the operator on the induced
representation have to use compatible representatives. The following
derived statement handles the extra residual factor in the operator
`Transfers.Operators.shifted` of `Classification.LeviSignedTrace`.

Suppose $\pi$ is a representation of $M$, $\theta$ is an automorphism,
and $\epsilon^2=1$ with $\theta(\epsilon)=\epsilon$.
Let $A$ be an equivalence from $\pi\circ\theta^{-1}$ to $\pi$, with
`FinitePairedAction` on its underlying endomorphism. Then
$\pi(\epsilon)A$ gives an extension for
$\operatorname{Int}(\epsilon)\circ\theta$. The conclusion specifies
the linear map exactly and gives it a `FinitePairedAction`. The new
group witnessing this last condition may differ from the original one.
In particular the statement identifies no new component character.

For a signed packet presentation, assume `SignedLifts`, natural
composable translates of the inducing maps, and a representation of the
normalizer on the induced space giving the self-maps of all words.
For each word $z$ take a representative $\epsilon$ satisfying
`ResidualComponent` for its residual label. The second clause
applies the shift by $(1,\epsilon)$ to the extension of $z$ for each
inducing class. The resulting map is precisely `R.shifted`, with finite
paired action. This implication uses the action on sections as an input.
It does not establish the transfer identity that defines a pairing.
