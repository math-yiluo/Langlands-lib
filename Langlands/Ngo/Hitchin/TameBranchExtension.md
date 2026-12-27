# Extending a neutral loop from a tame branch

`TameBranchExtensionStatement` concerns the extension clause of `NeutralKernel.Support.Disc.HasTameSheet`. It is a local input to the comparison of the component calculation in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3 (pp. 72–73), with the marked projections in §5.5 (p. 98).

Let $k$ be algebraically closed, let $p:Z\to X$ carry a finite group $G$ of deck transformations, and take a formal coordinate disc on $X$. On an open containing the image of the generic test, $p$ is étale and the action is transitive on geometric fibres. Write $J$ for the group representing units on the cover. A basis of a cocharacter lattice gives a power $K$ of $J$ with the combined action of $G$ on sheets and cocharacters. The datum `B` gives the norm to the neutral fixed group and its inclusion into $K$.

Choose a finite extension $F/k((t))$ with tame coordinates and generator $\sigma$. The spectrum of the integral closure of $k[[t]]$ in $F$ is a clopen branch of the pullback of the cover. Its closed point maps to a closed point $y$ of $Z$. Assume that every element fixing $y$ belongs to $\langle h\rangle$, that the order of $h$ is invertible in $k$, and that the character action $s$ has period dividing this order. The pairing is unchanged when $s$ and the action of $h$ are applied to its two arguments.

On $T=\operatorname{Spec} F$, use the lift $l$ along this branch and the projection $f$ to the punctured disc. An endomorphism of the test over the puncture acts on functions by $\sigma$ and translates the lift by $h^{-1}$. For a loop $z$ in the neutral fixed group, evaluate its image in $K$ on this sheet. If every character value is an integral unit and the residues kill the torsion in the coinvariants for $s$, then $z$ is the restriction of a section over the entire disc.

The geometry supplies one way to construct the section. Extend units on the chosen clopen branch by one on its complement. In a norm their values on this sheet then come only from powers of $h$. The character calculation uses an equivariant root of degree $\operatorname{ord}(h)$ to account for these factors.
