# Embedding a finite torsion module in its dual

Let $R$ be a principal ideal domain with fraction field $K$. Write $K/R$ for the quotient of the $R$-module $K$ by the image of the structure map. `TorsionEmbeddingStatement R` says that each finitely generated torsion $R$-module $M$ in the same universe as $R$ admits an injective $R$-linear map
$$
M \longrightarrow \operatorname{Hom}_R(M,K/R).
$$

This auxiliary assertion comes from the decomposition into cyclic modules in Mathlib's `Module.equiv_directSum_of_isTorsion`. On a cyclic factor $R/(d)$ with $d\ne 0$, the model pairing is $(x,y)\mapsto xy/d\bmod R$. The existence statement permits choices of cyclic coordinates and gives a lower bound for the length of the dual. In the application, $R$ is the ring of Witt vectors and $K/R$ is the coefficient module of Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter III, §5.2, p. 155. Naturality and compatibility with operators are separate questions.
