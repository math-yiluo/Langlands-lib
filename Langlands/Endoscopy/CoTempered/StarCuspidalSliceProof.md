# Extracting a supercuspidal quotient on a compact open slice

`starCuspidalSlice` proves `StarCuspidalSliceStatement` for $G=\mathrm{GL}_n(E)$ with $n>0$ and a Hausdorff locally compact totally disconnected group $H$. The field $E$ and the group $H$ have independent universe levels `u` and `g`. Both complex representation spaces have level `r`. This is a step in the study of Jacquet modules for the highest derivatives in [AGIKMS, Appendix C, Lemma C.3.1](https://arxiv.org/abs/2410.13504v3), pp. 170–171. The conclusion concerns only the action of $G$.

## Preserving the occurrence

Let $W$ be admissible for $G\times H$. Write the occurrence of the irreducible supercuspidal $\rho$ as a surjective $G$-map $q:S\to\rho$ on a $G$-subrepresentation of $W|_G$. In `StarCuspidalSlice.compact_slice`, lift a nonzero vector of $\rho$ to $v\in S$. Smoothness gives an open subgroup of $G\times H$ fixing $v$. Its preimage under $h\mapsto (1,h)$ contains a compact open subgroup $K$ by van Dantzig’s theorem. This refines the lift argument of `AubertLevi.exists_slice` so that averaging over $K$ is available.

The two actions commute, so $W^K$ is a $G$-subrepresentation, `secondFixed W K.toSubgroup`. The restriction of $q$ to $S\cap W^K$ is nonzero on $v$ and hence surjective by irreducibility. Moreover, `TwoFactorExistence.isAdmissible_of_le_secondFixed` gives admissibility of $W^K$ since its vectors fixed by an open $L\le G$ inject into $W^{L\times K}$. This argument needs no admissibility hypothesis on $W|_G$.

## From the slice to the whole restriction

`StarCuspidalSlice.quotient` pulls back $W^K$ and $\rho$ along the continuous group isomorphism from the Levi with one block of size $n$ to $G$. Admissibility, irreducibility and the subquotient relation pass to these pullbacks. `AllField.CuspidalSupport.singleBlockCuspidalityClause` turns supercuspidality of $\rho$ into cuspidality on the Levi. The second conclusion of `AllFieldBZ.CuspidalSupport.leviCuspidalConstituentTheorem` gives a surjective Levi intertwiner. Surjectivity of the group isomorphism makes this same linear map a $G$-intertwiner $Q:W^K\to\rho$.

`StarCuspidalSlice.projection` applies `Compact.CharZero.fixedProjection` to the smooth second action. It averages each vector over its finite $K$-orbit. Every $G$-operator intertwines the second action, so `averageMap_commute` makes the projection $P:W|_G\to W^K$ equivariant for $G$. By `fixedProjection_fixed`, $P$ is the identity on $W^K$. Thus $Q\circ P$ is a surjective $G$-intertwiner onto $\rho$.
