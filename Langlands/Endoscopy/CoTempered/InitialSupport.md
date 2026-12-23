# Residual support on the norm diagonal

In passing from a tempered member to the standard module of its Aubert dual in AGIKMS, Lemma 7.2.2(2), one needs good parity for the tempered residual parameter. `InitialSupportStatement` separates the comparison of infinitesimal parameters from the parity test. The target `InitialLanglands.Supported` is the residual support hypothesis used in the construction of the initial operators.

For a key $x$, `weights M x` counts the irreducible Weil constituents on the norm diagonal of both special linear factors. The full block list includes both members of every pair in the bad part.

Assume compatible models of the blocks, presentations by their traces, common Weil coordinates and a `StarCuspidalTrace` with the duality acting by the inverse of $U$. For a good tempered occurrence $\sigma$, suppose the dual of its representation has a standard module with residual representation in a tempered packet at $y$. Then
$$
\operatorname{weights}(y)\leq \operatorname{weights}(\sigma)
$$
as multisets, retaining every multiplicity. The comparison does not assume good parity at $y$.

The second conclusion also assumes the following facts.

* Among catalog blocks of Arthur length one, any two with a common infinitesimal constituent admit the same signs for invariant pairings (`InitialSupport.Parity`).
* A standard module exists for each dual in question, with the same ambient and residual sign.
* Every tempered class on the table occurs in a tempered packet.

Under these hypotheses the dual of every good tempered occurrence has standard data with a residual occurrence in a good tempered packet. The formulation uses only tempered packet coverage and the trace law on quotients of inductions.
