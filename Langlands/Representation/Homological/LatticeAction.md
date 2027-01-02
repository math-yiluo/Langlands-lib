# Compact open stabilizers of stable lattices

This module supplies the action hypotheses for the flag dimension lemma. Let a topological group $G$ act continuously by additive automorphisms on $E$, commuting with the action of $T$ from `StableLattice`. Then $gL$ is again a lattice stable under $t$. Translating by $g$ preserves inclusion and commutes with scaling, hence preserves the flag relation.

For openness, fix a lattice $L$. At every $(1,x)$ for $x\in L$, the action takes values locally in $L$ since $L$ is open. Compactness of $L$ and `IsCompact.eventually_forall_of_forall_eventually` give a single neighborhood of the identity on which $gL\subseteq L$. By continuity of inversion the reverse inclusion holds after further shrinking. This proves `opened`.

For compactness, assume `Contracts E t` and suppose a vector $a$ makes

$$
 G\longrightarrow E\times E,\qquad g\longmapsto (ga,g^{-1}a)
$$

a closed embedding. Choose $n$ with $t^n a\in L$. If $g$ stabilizes $L$ then $g$ and $g^{-1}$ carry $t^n a$ into $L$. Commutation shows that both coordinates of the displayed map lie in $t^{-n}L$. The preimage of the product of two copies of this compact set is compact by the closed embedding. The stabilizer is closed because it is an open subgroup, so is itself compact.

`action` combines these facts. For a Hausdorff totally disconnected $G$ and a topological additive group $E$, `bound` applies `Flag.dimension` with this action, the contraction and the length estimate from `StableLattice`. Given one stable lattice, its step index bounds the ambient projective dimension of all smooth complex representations in the indicated universe. The argument derives this criterion directly for use with a matrix space.
