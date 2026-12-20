# The marked constituent at and above the last length

This is the part of AGIKMS, Lemma 7.6.2, where the added GL block is on the distinguished line and its length $n$ is at least the top length $t$ of the string starting at $d$. The three lengths have the same parity. Write $T,\eta$ for the Aubert duals of the old and new irreducibles and $\sigma,\tau$ for their tempered labels in the mixed standard modules.

`MixedDescentStatement` assumes the negative GL realization of `MixedOccurrence`, Aubert exchange and `MixedDescent.Data`. The latter specifies the constituents of the relevant inductions, the tempered parameter and packet data, absence of blocks from $t$ onwards, the derivative order bound on the base and the one-step identities for centered induction and for commuting past the mixed segment. In the coincident case it includes `MixedEndpoint.Row`.

The statement combines the indicated implications on these data. It gives the added pair in the parameter of $\tau$. When $d=t$, the tempered chain reaches length $d$ and the subsequent full derivative vanishes. When $d<t$, the chain reaches $t-2$. In the latter case the length $t$ itself is among the steps. In the former it requires the separate mixed endpoint calculation.
