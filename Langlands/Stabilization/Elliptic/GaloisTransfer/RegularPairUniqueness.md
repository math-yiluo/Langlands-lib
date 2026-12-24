# Uniqueness of the regular pair coming from an endoscopic class

`GaloisTransfer.RegularPairUniquenessStatement` is the uniqueness half of `RegularTransferStatement` in `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer`, which formalizes the assignment of Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §6.10(b), p. 384. It uses the vocabulary of that module: `DualModel`, `GaloisEllipticTriple`, `EndoscopicClasses`, `RegularPair` and `ComesFrom`.

## Statement

Let $F$ be a number field, $G$ a group scheme over $F$, and $M$ a `DualModel` of $G$ in a matrix $L$-group. Let $A$ be an elliptic triple and $z$ an element of `EndoscopicClasses M A`. If two regular pairs $p=(c,\kappa)$ and $p'=(c',\kappa')$ both come from $z$ in the sense of `ComesFrom`, then $p=p'$: the strongly regular elliptic rational stable classes $c$ and $c'$ agree, and so do the elements $\kappa$ and $\kappa'$ of the Kottwitz group of the chosen centralizer.

Unlike `RegularTransferStatement`, the statement assumes neither that $G$ is quasi-split nor that the derived groups of its tori choices are simply connected. Those hypotheses concern the existence of a pair.

## Origin

In §6.10(b) the element $\gamma_0$ coming from $\gamma_H$ is chosen, and $\kappa$ is obtained from $s$ through the dual torus maps. The pair is well defined because two admissible embeddings of the centralizer of $\gamma_H$ into $G$ differ by conjugation, which identifies their stable classes, and because the element of the dual torus conjugate to $s$ does not depend on the conjugator. `RegularPairUniquenessStatement` records this well-definedness for the formal vocabulary of `RegularTransfer.lean`, where admissibility is expressed by the dual embeddings of `DualModel` and the stable class is indexed by `StrongClass`.
