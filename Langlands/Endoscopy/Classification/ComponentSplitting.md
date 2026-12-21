# Marking the irreducible summands of a component group action

`ComponentSplittingStatement` concerns a representation $\rho$ of a topological group $G$ on a complex vector space. Assume a [splitting](LocalIntertwining.md) as a finite sum of irreducible admissible representations $\tau_j$, and a finite abelian group $A$ acting by $G$-intertwiners $T_a$ on $\rho$. The action laws required are $T_0=1$ and $T_{a+b}=T_a T_b$.

The assertion is that there are inclusions and projections giving a possibly different splitting of $\rho$ by **the same indexed family** and characters $\chi_j\colon A\to\mathbb C^\times$ such that
$$
 T_a\iota_j(y)=\chi_j(a)\iota_j(y).
$$
A complex `AddChar` has nonzero values by the group law. The models may have infinite dimension. Isomorphic copies may occur and their characters need not agree. The equation concerns the chosen inclusions. It makes no scalar assertion on all embeddings of any one irreducible representation.

This is an internal algebraic step in marking the constituents of parabolic induction. Its motivation is the passage from a commuting action to packet characters in Arthur, *The Endoscopic Classification of Representations*, Prop. 2.4.3, pp. 102–105, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Prop. 3.4.4, pp. 74–76, especially (3.4.20)–(3.4.26). See the [source register](../../../notes/endoscopy/classification-sources.md) for editions and hashes. In that application one must still obtain a finite irreducible splitting and verify the action and its descent to the desired component quotient. There is no assertion here of analytic normalization, unitarity, or endoscopic transfer.
