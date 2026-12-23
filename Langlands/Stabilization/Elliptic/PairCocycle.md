# The central cocycle of a lift of a Kottwitz element

This is the cocycle step of the existence argument in R. Kottwitz, *Stable trace formula: elliptic singular terms*, Lemma 9.7, p. 396. The conventions for the datum are those of *Stable trace formula: Cuspidal tempered terms*, §§7.1–7.6, pp. 629–631.

Let $F$ be a number field, $a$ a choice of maximal torus $T$ and simply connected preimage $T_1$ for $G$, and $j$ the embedding of $\widehat T$ in a matrix dual model of $G$. Assume that $j$ takes the kernel of restriction to $\widehat T_1$ into $Z(\widehat G)$. For connected reductive $G$ this is the reverse implication in `DualModelCentreStatement`.

`PairCocycleStatement` asserts that each $\kappa$ in `kottwitzGroup a` lifts to $u\in\widehat T$ such that
$$
 c(\sigma)=j\bigl(u(\sigma u)^{-1}\bigr)
$$
is a continuous central cocycle, locally trivial at each finite and real place. Here `PairLift.act` evaluates $\sigma u$ by precomposing $u$ with the action of $\sigma^{-1}$ on cocharacters. `PairLift.cocycle` uses the indicated order of factors so that $s=j(u)$ satisfies $sxs^{-1}=c(\sigma)x$ for any lift $x$ acting on the torus as $\sigma$.

Local triviality means that for each of these places there is one $z\in Z(\widehat G)$ satisfying $z c(\sigma)x=xz$ for every $x$ above an element $\sigma$ of the decomposition group. At a complex place the local Galois group is trivial. No compatibility between choices of local $z$ is imposed.
