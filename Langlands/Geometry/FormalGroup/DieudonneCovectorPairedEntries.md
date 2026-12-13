# Paired entries of Witt covectors

Let $A$ and $B$ be algebras over a perfect field $k$ of prime characteristic $p$, let $S$ be a subalgebra of $A\times B$, and let $L$ be a $k$-subspace of $A\times B$. The Witt submodule `pairedEntries` consists of a pair of full covectors obtained by projecting a covector over $S$ and adding a pair supported at the initial position with entry in $L$.

This construction uses linearity of covector maps and the residue field action on single entries. The identity `zeroLift_add_single` separates the initial term from the shifted covector, using `coeff_zero_add_single` at index zero and Verschiebung at positive indices. Consequently adding a single entry adds its value to the initial coordinate.

If $S\subseteq L$, `initial_mem_of_pairedEntries` puts the pair of initial entries in $L$. Conversely `mem_pairedEntries` places any pair with finite support, initial entry in $L$ and all subsequent entries in $S$ in the submodule. The positive-index entries form a covector over $S$ with eventually zero tail. Projecting its zero lift recovers the two tails, and adding the prescribed initial entries recovers the pair.
